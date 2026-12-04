-- Prove2me | Theorems.hex_a5.hex_5a.Thm_GlobalTheory_UU_ProdTransl_prodExp_of_normAt
-- name    : GlobalTheory.UU.ProdTransl.prodExp_of_normAt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:50:27.887981+00:00
-- url     : https://prove2.me/theorems/a55a1718-8e43-5a97-b42b-b634fea50116
-- title:
--   Prod Transl: prod Exp of norm At
-- statement:
--   The Prod Transl construction uses the prod Exp of norm At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ProdExpOppositeTranslates.lean#L119-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ProdExpOppositeTranslates.lean#L119-L168

import Mathlib
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_09.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_SectionArithmetic
import Definitions.hex_10.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_WCompat
import Definitions.hex_99.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsUniqueSamePt
import Definitions.hex_b7.hex_11.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_SvalTwistOne
import Definitions.hex_ff.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CubNDescentTelescope
import Definitions.hex_02.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CompOneLeft
import Definitions.hex_8d.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsLimitUnit
import Definitions.hex_b7.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpansionTranslateTorus
import Definitions.hex_7b.hex_41.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ProdExpOppositeTranslates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU
open GlobalTheory GlobalTheory.UU GlobalTheory.UU.ProdTransl
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegPre R}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))} {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G]

theorem GlobalTheory.UU.ProdTransl.prodExp_of_normAt (hG : GlobalFnsSt) (U : PreU I D A G) {W : Type} [CommRing W] [Algebra R W]
    (a a' : Multiplicative D.X →* Wˣ) (x : TA R W ⟶ G) (k : ℕ) (hx : U.TorPt a x) (hx' : U.TorPt a' (x ^ k)⁻¹)
    (ν) (hν : U.NormAt x ν) (ν') (hν' : U.NormAt (x ^ k)⁻¹ ν')
    (σ : U.SecGT (TA R W) k) (ϑ : U.SecGT (TA R W) 1) (f) (g) (hf : U.ExpT (TA R W) k σ f)
    (hg : U.ExpT (TA R W) 1 ϑ g) :
    ∃ τ : U.SecGT (TA R W) (k + 1), U.ProdExp (TA R W) (twist a f) (twist a' g) τ := by sorry
