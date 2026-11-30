-- Prove2me | Theorems.hex_80.hex_83.Thm_UpperTheory_KN_exists_galois_stable_lattice_of_period_data
-- name    : UpperTheory.KN.exists_galois_stable_lattice_of_period_data
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:18:52.145143+00:00
-- url     : https://prove2.me/theorems/8083c71b-f593-562b-8997-b92fd1fadea7
-- title:
--   KN: exists galois stable lattice of period data
-- statement:
--   The KN construction uses the exists galois stable lattice of period data property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/DeRhamLattices/ExistsGaloisStableLatticeOfPeriodData.lean#L79-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/DeRhamLattices/ExistsGaloisStableLatticeOfPeriodData.lean#L79-L96

import Mathlib
import Definitions.hex_53.hex_01.Def_Development_AutomorphicArithmetic_CyclotomicBounds_DeRhamLattices_HasPres
import Definitions.hex_76.hex_ce.Def_Development_AutomorphicArithmetic_CyclotomicBounds_DeRhamLattices_AdmissibleLatticesCommensurable
import Definitions.hex_19.hex_ae.Def_Development_AutomorphicArithmetic_CyclotomicBounds_DeRhamLattices_ExistsLatticeEqAddSmulOfStableFgSubmodule
import Definitions.hex_f1.hex_11.Def_Development_AutomorphicArithmetic_CyclotomicBounds_DeRhamLattices_ExistsLinearEquivQuotientOfLatticeSum
import Definitions.hex_a7.hex_55.Def_Development_AutomorphicArithmetic_CyclotomicBounds_DeRhamLattices_ExistsGaloisStableLatticeOfPeriodData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations TensorProduct UpperTheory.KN

theorem UpperTheory.KN.exists_galois_stable_lattice_of_period_data :
    ∀ {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
      [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
      {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
      [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
      [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR] (PD : PeriodData G Qp K₀ K B BdR)
      {LL : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [IsTopologicalRing LL]
      {O : Type} [CommRing O] [IsDomain O] [IsPrincipalIdealRing O] [Algebra O LL] [IsFractionRing O LL] {nn : ℕ}
      (emb : ZMod nn → (K₀ →ₐ[Qp] LL)) (lam : O) (jT : ZMod nn → ℤ → ℤ) (cT : G → Polynomial LL)
      {m : ℕ} (F : Fin m → tableLineDegreeTwo.FullRep PD emb lam jT cT) (Λ : Lattice (O := O) (tableLineDegreeTwo.piRep F))
      {A : Type} [AddCommGroup A] [Module O A] [Module.Finite O A] (j : A →ₗ[O] (∀ k, (F k).V)) (actA : G → A → A)
      {E : Type} [AddCommGroup E] [Module O E] (act : G → E → E) (S : Submodule O E) (q : A →ₗ[O] (E ⧸ S)) (c : O),
      Function.Injective j → (∀ g a, j (actA g a) = tableLineDegreeTwo.piRep F g (j a)) → Function.Surjective q →
      (∀ g a x, q a = Submodule.Quotient.mk x → q (actA g a) = Submodule.Quotient.mk (act g x)) →
      c ≠ 0 → (∀ y : E ⧸ S, c • y = 0) → tableLineDegreeTwo.AdmQ PD emb lam jT cT act S := by sorry
