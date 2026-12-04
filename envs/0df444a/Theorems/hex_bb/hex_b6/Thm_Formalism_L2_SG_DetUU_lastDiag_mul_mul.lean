-- Prove2me | Theorems.hex_bb.hex_b6.Thm_Formalism_L2_SG_DetUU_lastDiag_mul_mul
-- name    : Formalism.L2.SG.DetUU.lastDiag_mul_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T00:40:49.348297+00:00
-- url     : https://prove2.me/theorems/bbb660a4-625f-5ba0-b912-338e979fad94
-- title:
--   Det UU: last Diag mul mul
-- statement:
--   The Det UU construction uses the last Diag mul mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/GramDeterminantOfGenericIndex.lean#L66-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/GramDeterminantOfGenericIndex.lean#L66-L70

import Mathlib
import Definitions.hex_ad.hex_04.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LoopsTies
import Definitions.hex_31.hex_b6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_GramDeterminantOfGenericIndex
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.DetUU
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E} {r : ℕ} {T T' : E}
open Formalism.MainNotions.S

theorem Formalism.L2.SG.DetUU.lastDiag_mul_mul (c c' : E) (X : Matrix (Fin (r + 1)) (Fin (r + 1)) E) :
    lastDiag c * X * lastDiag c' = lastDiag (c * X (Fin.last r) (Fin.last r) * c') := by sorry
