-- Prove2me | Theorems.hex_5f.hex_4d.Thm_UpperTheory_KN_exists_admissible_extension_latticeTensor
-- name    : UpperTheory.KN.exists_admissible_extension_latticeTensor
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T02:49:27.298337+00:00
-- url     : https://prove2.me/theorems/5f4d2763-8b14-5f98-8207-8c40784ca073
-- title:
--   KN: exists admissible extension lattice Tensor
-- statement:
--   The KN construction uses the exists admissible extension lattice Tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/DeRhamLattices/ExistsAdmissibleExtensionLatticeTensor.lean#L25-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/DeRhamLattices/ExistsAdmissibleExtensionLatticeTensor.lean#L25-L124

import Mathlib
import Definitions.hex_53.hex_01.Def_Development_AutomorphicArithmetic_CyclotomicBounds_DeRhamLattices_HasPres
import Definitions.hex_9a.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ActExtLApply
import Definitions.hex_4d.hex_ed.Def_Development_AutomorphicArithmetic_CyclotomicBounds_DeRhamLattices_ExistsAdmissibleLatticeMatrixOfPeriodData
import Definitions.hex_6a.hex_7e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_TmulSurjectiveRankOne
import Definitions.hex_10.hex_b4.Def_Development_AutomorphicArithmetic_CyclotomicBounds_DeRhamLattices_ExistsAdmissibleExtensionLatticeTensor
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_80.hex_7f.Thm_GlobalTheory_NRows_Inputs_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations TensorProduct UpperTheory.KN

theorem UpperTheory.KN.exists_admissible_extension_latticeTensor :
    ∀ {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
      [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
      {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
      [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
      [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR] (PD : PeriodData G Qp K₀ K B BdR)
      {LL : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [IsTopologicalRing LL]
      {O : Type} [CommRing O] [IsDomain O] [IsPrincipalIdealRing O] [Algebra O LL] [IsFractionRing O LL] {nn : ℕ}
      (emb : ZMod nn → (K₀ →ₐ[Qp] LL)) (lam : O) (jT : ZMod nn → ℤ → ℤ) (cT : G → Polynomial LL)
      {Xs : Type} {n : ℕ} (N : Xs → (G →* Matrix (Fin n) (Fin n) O)) (θ χ : G →* Oˣ) (p : Xs)
      {V : Type} [AddCommGroup V] [Module LL V] [Module O V] [IsScalarTower O LL V] {ρ : Representation LL G V}
      (L : Lattice (O := O) ρ) (X : Type) [AddCommGroup X] [Module O X] (z : G → ↥L.T ⊗[O] X)
      (iW : V →ₗ[LL] (Fin n → LL)) (e : Fin n → LL) (x₀ : X),
      χ = θ → lam ≠ 0 → (∀ x, tableLineDegreeTwo.IsFull PD emb lam jT cT (matRep (mapM (algebraMap O LL) (twistM (N x) θ)))) →
      HasPres LL N (fun g => tableLineDegreeTwo.actTw L X χ g) z →
      Function.Injective iW → (∀ g v, iW (ρ g v) = ((θ g : Oˣ) : O) • ((N p g).map (algebraMap O LL)).mulVec (iW v)) →
      e ≠ 0 → (∀ g, ((N p g).map (algebraMap O LL)).mulVec e = e) → (∀ x : X, ∃ c : O, x = c • x₀) →
      ∀ b : ℕ, (∀ x : X, lam ^ b • x = 0) → tableLineDegreeTwo.AdmQ PD emb lam jT cT (tableLineDegreeTwo.actExt L X χ z) (tableLineDegreeTwo.kerExt L X lam b) := by sorry
