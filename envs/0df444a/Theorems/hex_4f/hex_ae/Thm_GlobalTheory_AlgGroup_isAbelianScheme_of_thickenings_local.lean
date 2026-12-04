-- Prove2me | Theorems.hex_4f.hex_ae.Thm_GlobalTheory_AlgGroup_isAbelianScheme_of_thickenings_local
-- name    : GlobalTheory.AlgGroup.isAbelianScheme_of_thickenings_local
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T22:35:41.728606+00:00
-- url     : https://prove2.me/theorems/4faeca98-1bdd-5b9d-b2c7-2a8f77703af8
-- title:
--   Alg Group: is Abelian Scheme of thickenings local
-- statement:
--   The Alg Group construction uses the is Abelian Scheme of thickenings local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsAbelianSchemeOfThickeningsLocal.lean#L19-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsAbelianSchemeOfThickeningsLocal.lean#L19-L56

import Mathlib
import Definitions.hex_1f.hex_70.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__FormalAlgebraisation_7c2ebf494af3a4ae
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_67.hex_de.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Clauses
import Definitions.hex_9c.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsAbelianSchemeOfAbelianThickenings
import Definitions.hex_83.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EgaHolds
import Definitions.hex_ef.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAbelianSchemeOfThickeningsLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.AlgGroup
open GlobalTheory.LN GlobalTheory.UU GlobalTheory.AbLaw.Seesaw

theorem GlobalTheory.AlgGroup.isAbelianScheme_of_thickenings_local (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R]
    [IsNoetherianRing R] (I : Ideal R) (hI : I ≠ ⊤) (hc : IsAdicComplete I R)
    (hc' : IsAdicComplete (IsLocalRing.maximalIdeal R) R)
    (Y : ∀ e : ℕ, Over (Spec (CommRingCat.of (R ⧸ I ^ (e + 1))))) [∀ e, GrpObj (Y e)]
    (β : ∀ e, (Y e).left ⟶ (Y (e + 1)).left) (hY : ∀ e, IsAbelianScheme (Y e))
    (hβ : ∀ e, IsGrpPullback (Y e) (Y (e + 1)) (thickTrans R I e) (β e))
    (B : Over (Spec (CommRingCat.of R))) (b : ∀ e, (Y e).left ⟶ B.left) (hB : IsProjBy B.hom)
    (hs : Smooth B.hom) (hb : ∀ e, IsPullback (b e) (Y e).hom B.hom (thick R I e))
    (hβb : ∀ e, β e ≫ b (e + 1) = b e) :
    ∃ _ : GrpObj B, IsAbelianScheme B ∧ ∀ e, IsGrpPullback (Y e) B (thick R I e) (b e) := by sorry
