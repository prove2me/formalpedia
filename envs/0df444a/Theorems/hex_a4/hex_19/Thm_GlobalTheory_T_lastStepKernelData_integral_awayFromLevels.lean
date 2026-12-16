-- Prove2me | Theorems.hex_a4.hex_19.Thm_GlobalTheory_T_lastStepKernelData_integral_awayFromLevels
-- name    : GlobalTheory.T.lastStepKernelData_integral_awayFromLevels
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T14:55:12.566353+00:00
-- url     : https://prove2.me/theorems/a419dfbd-f171-5542-9d61-7fdbdab282ac
-- title:
--   T: last Step Kernel Data integral away From Levels
-- statement:
--   The T construction uses the last Step Kernel Data integral away From Levels property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LastStepKernelDataIntegralAwayFromLevelsStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LastStepKernelDataIntegralAwayFromLevelsStatement.lean#L7-L8

import Mathlib
import Definitions.hex_fe.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LastStepKernelDataIntegralAwayFromLevels
import Definitions.hex_42.hex_1c.Def_Formalism_LocalToGlobal_KernelLattices_TopPin
import Definitions.hex_f5.hex_3b.Def_Formalism_LocalToGlobal_KernelLattices_FirstKernelLawReading
import Definitions.hex_ac.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LastStepKernelDataIntegralAwayFromLevelsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Col Formalism.HermitianLatticesTheory Formalism.L2.DIV Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.lastStepKernelData_integral_awayFromLevels : ∀ (D : D7) (L : SizeData₂ D) (hT : GatTies D) (Gi : G.Inst D L) (Gl : G.LatInst D) (K : G.Consts) (Y : DivX D) (cX : ExtraC) (ex : Extra D L hT Gi Gl K Y cX) (t : KerEntTied ex), t.TopPinned → t.TopInt := by sorry
