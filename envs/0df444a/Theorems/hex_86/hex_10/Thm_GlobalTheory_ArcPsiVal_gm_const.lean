-- Prove2me | Theorems.hex_86.hex_10.Thm_GlobalTheory_ArcPsiVal_gm_const
-- name    : GlobalTheory.ArcPsiVal.gm_const
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T21:23:41.664224+00:00
-- url     : https://prove2.me/theorems/8610e4a3-e5e3-560a-9d34-598aa1cb7593
-- title:
--   Arc Psi Val: gm const
-- statement:
--   The Arc Psi Val construction uses the gm const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ArcDataPsiValuationEqHalfForm.lean#L16-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ArcDataPsiValuationEqHalfForm.lean#L16-L27

import Mathlib
import Definitions.hex_0e.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsFrameIff
import Definitions.hex_04.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ArcDatumMatchLengthSymmPreimages
import Definitions.hex_57.hex_d1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalB
import Definitions.hex_24.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ArcDataPsiValuationEqHalfForm
import Theorems.hex_22.hex_3e.Thm_GlobalTheory_AmpleLocal_gm_const

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT GlobalTheory.LN GlobalTheory.Ex GlobalTheory.OneBasis
noncomputable section
open GlobalTheory GlobalTheory.ArcPsiVal

theorem GlobalTheory.ArcPsiVal.gm_const {K F : Type} [Field K] [Field F] (g : K →+* F) (z : Sp F) (U : (Sp K).Opens) (hz : spMap g z ∈ U)
    (C : Γ(Sp K, U)ˣ) (c : K) (hC : C.val = resTop _ (scal (𝟙 (Sp K)) c)) :
    (gm (spMap g) z U C).val = toStk z (g c) := by sorry
