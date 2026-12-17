-- Prove2me | Theorems.hex_b0.hex_12.Thm_P2M_GlobalTheory_Mum_Two_ActPull_prod_O__951f96332aa6
-- name    : P2M_GlobalTheory_Mum_Two_ActPull_prod_O__951f96332aa6
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:29:31.460612+00:00
-- url     : https://prove2.me/theorems/b012784a-6988-5fbb-82c6-b7ed4933af2e
-- title:
--   P2 M Global Theory Mum Two Act Pull prod O  951f96332aa6: P2 M Global Theory Mum Two Act Pull prod O  951f96332aa6
-- statement:
--   The P2 M Global Theory Mum Two Act Pull prod O  951f96332aa6 construction uses the P2 M Global Theory Mum Two Act Pull prod O  951f96332aa6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorusExtensionPointActionPullbackData.lean#L109-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorusExtensionPointActionPullbackData.lean#L109-L112

import Mathlib
import Definitions.hex_f5.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusHomOfIff
import Definitions.hex_29.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TwistBaseChangeAndValuationStatements
import Definitions.hex_d2.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationEndomorphismsToCompleteDvr
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_fd.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusExtensionPointActionPullbackData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT GlobalTheory.Mum GlobalTheory.Mum.Two
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.Two GlobalTheory.Mum.Two.ActPull
open GlobalTheory.ArcPull GlobalTheory.PullLinear
open GlobalTheory.PsiEvenPull (proj)
variable {R R' : Type} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R']

theorem P2M_GlobalTheory_Mum_Two_ActPull_prod_O__951f96332aa6 (D : DegPre R) {T : Over (Spec (CommRingCat.of R))} (p : T ⟶ D.P.A) (x : D.X) {U : Type} [CommGroup U]
    (h : (T.left ⟶ D.P.A.left) → U) : ∏ k, h (D.Oφ p x k) ^ Oε k = (∏ k, h (D.Oφ p x k) ^ Oinvε k)⁻¹ := by sorry

alias «GlobalTheory».«Mum».«Two».«ActPull».«prod_Oε» := P2M_GlobalTheory_Mum_Two_ActPull_prod_O__951f96332aa6
