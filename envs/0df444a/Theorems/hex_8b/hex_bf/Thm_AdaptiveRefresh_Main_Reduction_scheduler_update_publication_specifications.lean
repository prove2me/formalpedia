-- Prove2me | Theorems.hex_8b.hex_bf.Thm_AdaptiveRefresh_Main_Reduction_scheduler_update_publication_specifications
-- name    : AdaptiveRefresh.Main.Reduction.scheduler_update_publication_specifications
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-17T00:29:12.557531+00:00
-- url     : https://prove2.me/theorems/8bbf8e7b-bad6-5f2d-831c-41042699feff
-- title:
--   An installed scheduler update publishes its output and charges its work
-- statement:
--   The publication step preserves the root state and sampler observations and certifies the new update budget.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_89.hex_50.Def_AdaptiveRefresh_Main_Reduction_SchedulerUpdatePublication

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
set_option linter.unusedVariables false

open VehicleRoutingSurvey.Routing
open private capacityLogFactor from Definitions.hex_e1.hex_47.Def_AdaptiveRefresh_Main_Reduction_SchedulerParameters
open private publicationSnapshot from Definitions.hex_ab.hex_84.Def_AdaptiveRefresh_Main_Reduction_SchedulerCheckpointBatch

namespace AdaptiveRefresh.Main.Reduction

theorem scheduler_update_publication_specifications :
  (∀ {P replayPre replayPost gatePre gatePost restorePre restorePost publishPre publishPost decomposer : OnlineProgram}
    {regs : List (Bool × ℕ)} {erase birth bits floor slots n m T maxBirth strength childPC entry resume limit : ℕ}
    {rootRate birthRate eraseRate absolute elapsed : ℕ} {ε C φ A : ℝ} {samplerBounds : ResourceBounds}
    {G : Graph} {S strategy : Strategy} {tape : BucketTape} {oldState s root : InteractionState}
    {full oldUnread tapes : Fin (slots+1) → BucketTape} {origin : ArithmeticState}
    {authority : Option (ℕ → Strategy → BucketTape → Prop)} {first prior sourceFrame : Snapshot}
    (old : BernsteinPublicCheckpoint P decomposer entry regs C φ ε samplerBounds slots n m T maxBirth strength limit
      rootRate (256*(bits+1)) birthRate eraseRate G S strategy tape full first prior oldState oldUnread authority)
    (ω : BucketTape)
    (replay : P = replayPre++(schedulerFrameReplayCode replayPre.length gatePre.length erase birth).map .core++replayPost)
    (gate : P = gatePre++[.core (.natConst 8 1),.core (.natBranch 63 8 restorePre.length publishPre.length)]++gatePost)
    (restore : P = restorePre++(schedulerInitialRestoreCode restorePre.length publishPre.length).map .core++restorePost)
    (publish : P = publishPre++schedulerPublishCode publishPre.length resume regs++publishPost)
    (ready : BernsteinReplayExit replayPre.length regs C φ ε A samplerBounds bits floor slots n m maxBirth strength childPC s tapes authority)
    (memory : BernsteinReplayMemory false limit origin s.machine) (tag : s.machine.nr 63 = 2)
    (rootYield : BernsteinSourceYield decomposer n m T φ G strategy tape root)
    (rootMatches : ready.root = root.machine) (graphMatches : root.G = s.G)
    (source : BernsteinSourceContinuation decomposer n m T C φ G strategy tape root ready.pieces)
    (unitPrefix : ∀ i ≤ rootYield.tick,
      UnweightedInput (interaction decomposer n m 0 T φ G false strategy tape i).G)
    (reported : root.outputs = old.publication.root.outputs++[sourceFrame])
    (unchanged : s.outputs = oldState.outputs) (nonnegative : 0 ≤ ε*φ^5/(2*C^2))
    (beforeRoot : BernsteinRootBuffers decomposer entry regs n m φ G origin root.machine)
    (rootFrame : BernsteinRootBufferFrame beforeRoot.buffer origin s.machine)
    (metadata : metadataHead (atContext origin 1)+9 ≤ origin.nr 56)
    (position : BernsteinCheckpointTime P slots n m T ε G S full absolute (oldState,oldUnread))
    (replayed : (bernsteinRoutedStep slots P n m T ε G S)^[elapsed] (oldState,oldUnread) = (s,tapes))
    {editCount retired nativeTicks rootTicks scanTicks childTicks : ℕ}
    (accounts : SchedulerFrameAccounts birthRate eraseRate (old.charge.accounts.map ChildWorkAccount.records).sum
      (old.charge.accounts.map ChildWorkAccount.work).sum sourceFrame.H.length childTicks (s.machine.nr 59))
    (allocated : s.machine.nr 59 ≤ oldState.machine.nr 59+sourceFrame.H.length)
    (nativeBefore : old.nativeFirst.work ≤ old.publication.root.work)
    (nativeWork : root.work = old.publication.root.work+nativeTicks)
    (preWork : oldState.work ≤ s.work)
    (preBudget : s.work ≤ oldState.work+rootTicks+scanTicks+childTicks+2)
    (bitPositive : 0 < bits) (edits : editCount ≤ sourceFrame.H.length) (retire : retired ≤ sourceFrame.H.length+1)
    (rootCharge : rootTicks ≤ rootRate*(nativeTicks+1))
    (scans : scanTicks ≤ (28*bits+158)*editCount+(8*bits+75)*retired+(8*bits+25)),
    let step := bernsteinRoutedStep slots P n m T ε G S
    let ticks := bernsteinReplayExitTicks s.machine
    let before := step^[ticks] (s,tapes)
    let out := step before
    let frame := publicationSnapshot before.1
    out.1.outputs = oldState.outputs++[frame] ∧
      out.1.work = frame.work ∧ out.1.work = s.work+(ticks+1) ∧ out.1.machine.nr 59 = s.machine.nr 59 ∧
      SchedulerRootRestoreFrame s.machine out.1.machine ∧
      BernsteinCheckpointTime P slots n m T ε G S full (ticks+(elapsed+absolute)+1) out ∧
      ∃ current : BernsteinPublicCheckpoint P decomposer entry regs C φ ε samplerBounds slots n m T maxBirth strength limit
        rootRate (256*(bits+1)) birthRate eraseRate G S strategy tape full first frame out.1 out.2 authority,
        current.publication.root = root ∧ current.publication.rootBuffers.buffer.nr = beforeRoot.buffer.nr ∧
        BernsteinLedgerPublicationMatch ready.cursor.pieces current.publication.ledger ∧
        current.charge.accounts = accounts.charge.accounts) ∧
  (Bernstein59FinishUpdate) := by sorry

end AdaptiveRefresh.Main.Reduction
