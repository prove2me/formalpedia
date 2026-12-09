-- Prove2me | Theorems.hex_74.hex_d5.Thm_GlobalTheory_UnipKill_hypRot_mulVec
-- name    : GlobalTheory.UnipKill.hypRot_mulVec
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-09T00:46:13.117732+00:00
-- url     : https://prove2.me/theorems/74d5e3c8-b578-5f05-852f-74924457f676
-- title:
--   Unip Kill: hyp Rot mul Vec
-- statement:
--   The Unip Kill construction uses the hyp Rot mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsUnitaryStabilizerScalingIsotropic.lean#L15-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsUnitaryStabilizerScalingIsotropic.lean#L15-L18

import Mathlib
import Definitions.hex_a8.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OneAddSmulVecMulVecMulVec
import Definitions.hex_1c.hex_77.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitaryStabilizerScalingIsotropic
import Theorems.hex_5e.hex_fe.Thm_Formalism_L2_Pj_LieAlg_herm
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.ChartRestriction.G.FD NumberField GlobalTheory.UnipKill
open GlobalTheory GlobalTheory.UnipKill
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {N : ℕ}

theorem GlobalTheory.UnipKill.hypRot_mulVec (X : Data E N) (ξ η : Fin N → E) (a b : E) (x : Fin N → E) :
    (1 + a • rk1 X.Gm ξ η + b • rk1 X.Gm η ξ).mulVec x =
      x + (a * herm X.Gm x η) • ξ + (b * herm X.Gm x ξ) • η := by sorry
