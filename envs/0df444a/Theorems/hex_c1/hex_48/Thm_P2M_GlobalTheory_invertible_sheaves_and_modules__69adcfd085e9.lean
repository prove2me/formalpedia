-- Prove2me | Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
-- name    : P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T08:48:24.546577+00:00
-- url     : https://prove2.me/theorems/c148fc6c-2583-59af-9836-9560b6743dae
-- title:
--   P2 M Global Theory invertible sheaves and modules  69adcfd085e9: P2 M Global Theory invertible sheaves and modules  69adcfd085e9
-- statement:
--   The P2 M Global Theory invertible sheaves and modules  69adcfd085e9 construction uses the P2 M Global Theory invertible sheaves and modules  69adcfd085e9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/ExistsIsGenOfUniqueFactorizationMonoid.lean#L675-L699
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/ExistsIsGenOfUniqueFactorizationMonoid.lean#L675-L699

import Mathlib
import Definitions.hex_d7.hex_29.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_BijectiveSmulChartSec
import Definitions.hex_b7.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsQuasicoherentOfForallExistsAffine
import Definitions.hex_0d.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsUnitSmulEqOfBijectiveToSpanSingleton
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_35.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsIsGenOfUniqueFactorizationMonoid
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
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory
open LB

theorem P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9.{v} :
    (∀ (X : Scheme.{0}) (F : X.Modules),
      (∀ x : X, ∃ (U : X.Opens) (_ : x ∈ U) (e : Γ(F, U)), ∀ (V : X.Opens) (h : V ≤ U),
        Function.Bijective fun a : Γ(X, V) => a • F.presheaf.map (homOfLE h).op e) →
      ∃ L : LB X, L.IsLB ∧ Nonempty (toMod L ≅ F)) ∧
    (∀ (R : Type) [CommRing R],
      (∀ L : LB (Sp R), L.IsLB → Module.Invertible R (LB.Sec L)) ∧
      (∀ (N : Type v) [AddCommGroup N] [Module R N], Module.Invertible R N →
        ∃ L : LB (Sp R), L.IsLB ∧ Nonempty (LB.Sec L ≃ₗ[R] N)) ∧
      (∀ L : LB (Sp R), L.IsLB → ((∃ t : LB.Gen L, t.IsGen) ↔ Module.Free R (LB.Sec L))) ∧
      (∀ L M : LB (Sp R), L.IsLB → M.IsLB →
        (LBIso L M ↔ Nonempty (LB.Sec L ≃ₗ[R] LB.Sec M))) ∧
      ((IsLocalRing R ∨ Finite (MaximalSpectrum R) ∨
          (∃ _ : IsDomain R, IsPrincipalIdealRing R ∨ UniqueFactorizationMonoid R)) →
        ∀ L : LB (Sp R), L.IsLB → ∃ t : LB.Gen L, t.IsGen)) ∧
    (∀ (X : Scheme.{0}) (L M : LB X) (hL : L.IsLB) (hM : M.IsLB) (φ : toMod L ≅ toMod M),
      ∃! w : LB.Gen (LB.div M L), ∃ hw : w.IsGen, isoOfGen hL hM w hw = φ) := by sorry

alias «GlobalTheory».«invertible_sheaves_and_modules».«» := P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
