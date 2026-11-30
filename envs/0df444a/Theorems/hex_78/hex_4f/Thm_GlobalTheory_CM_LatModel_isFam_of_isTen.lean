-- Prove2me | Theorems.hex_78.hex_4f.Thm_GlobalTheory_CM_LatModel_isFam_of_isTen
-- name    : GlobalTheory.CM.LatModel.isFam_of_isTen
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:21:12.861133+00:00
-- url     : https://prove2.me/theorems/784f0a89-834e-4e75-b703-f5997ad37879
-- title:
--   Lat Model: is Fam of is Ten
-- statement:
--   The Lat Model construction uses the is Fam of is Ten property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/CMLattices/IsEmptyCmLatZero.lean#L541-L544
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/CMLattices/IsEmptyCmLatZero.lean#L541-L544

import Mathlib
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_57.hex_16.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_PrincipalRootReZeroImSq
import Definitions.hex_40.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsEquivOfSumEq
import Definitions.hex_c8.hex_58.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_EqZeroOfOppositeSign
import Definitions.hex_e3.hex_43.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TwoMulEqOfIsTypeFn
import Definitions.hex_60.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IsEmptyCmLatZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Polynomial
open scoped TensorProduct Pointwise
open GlobalTheory GlobalTheory.CM GlobalTheory.CM.LatModel
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}

theorem GlobalTheory.CM.LatModel.isFam_of_isTen {R : Type} [CommRing R] {ω : R} {C : Ell H R ω} {D : Datum H} {h : D.La → D.La → OK H}
    {T : PAT H (AlgebraicGeometry.Spec (CommRingCat.of R))} (t : IsTen C D h T) : IsFam C T h ⊤ fun a => t.ten.tmul a.1 := by sorry
