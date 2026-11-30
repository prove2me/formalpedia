-- Prove2me | Theorems.hex_80.hex_91.Thm_GlobalTheory_CechDR_tri_res_pullO
-- name    : GlobalTheory.CechDR.tri_res_pullO
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-25T14:52:13.976415+00:00
-- url     : https://prove2.me/theorems/8091489b-b81f-4cc3-b247-9f44932bb891
-- title:
--   Cech DR: tri res pull O
-- statement:
--   The Cech DR construction uses the tri res pull O property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StructureSheafCohomologyPullbackCompCupId.lean#L119-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StructureSheafCohomologyPullbackCompCupId.lean#L119-L132

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AxesVanishingStructureSheafDegOne
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_bd.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StructureSheafCohomologyPullbackCompCupId
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry KaehlerDifferential MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.AbCoh
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CechDR
variable {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] {X X' X'' : Scheme.{0}}
  {s : X ⟶ Sp R} {s' : X' ⟶ Sp R'} {s'' : X'' ⟶ Sp R''} {σ : R →+* R'} {τ : R' →+* R''}
  {ψ : X'' ⟶ X'} {φ : X' ⟶ X}

theorem GlobalTheory.CechDR.tri_res_pullO (h' : ψ ≫ s' = s'' ≫ spMap τ) :
    (∀ a : HO1 s', (cechTriplePullbackSecond (φ := φ) h').pull1 ((pairRes φ s').pull1 a) =
      (cechTripleRestrictFirst ψ φ s'').pull1 ((pairPull h').pull1 a)) ∧
    (∀ a : HO2 s', (cechTriplePullbackSecond (φ := φ) h').pull2 ((pairRes φ s').pull2 a) =
      (cechTripleRestrictFirst ψ φ s'').pull2 ((pairPull h').pull2 a)) ∧
    (∀ a : GlobForm s', pullGlob1 (cechTriplePullbackSecond (φ := φ) h') (pullGlob1 (pairRes φ s') a) =
      pullGlob1 (cechTripleRestrictFirst ψ φ s'') (pullGlob1 (pairPull h') a)) := by sorry
