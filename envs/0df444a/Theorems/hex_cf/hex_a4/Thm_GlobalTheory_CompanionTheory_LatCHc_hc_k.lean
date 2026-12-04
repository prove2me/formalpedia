-- Prove2me | Theorems.hex_cf.hex_a4.Thm_GlobalTheory_CompanionTheory_LatCHc_hc_k
-- name    : GlobalTheory.CompanionTheory.LatCHc.hc_k
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T15:31:27.585722+00:00
-- url     : https://prove2.me/theorems/cfa49895-d886-5d3f-a4c5-c5dbdb91576a
-- title:
--   Lat CHc: hc k
-- statement:
--   The Lat CHc construction uses the hc k property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FontaineLatticeDpowClosed.lean#L19-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FontaineLatticeDpowClosed.lean#L19-L26

import Mathlib
import Definitions.hex_77.hex_de.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatCDefs
import Definitions.hex_85.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsAdicCompleteOfEquiv
import Definitions.hex_ea.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeDpowClosedOfHyp
import Definitions.hex_d8.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FontaineLatticeDpowClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GroundTheory.PAdicHodge Formalism.Per6 DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Lat
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LatCHc

theorem GlobalTheory.CompanionTheory.LatCHc.hc_k : ∀ (l : ℕ) [Fact l.Prime] (M k : ℕ),
    Lat.DPClosed (Lat.ι (Lat.fk l k) (xi0 l) l M) (Lat.γB (Lat.fk l k) (xi0 l)) := by sorry
