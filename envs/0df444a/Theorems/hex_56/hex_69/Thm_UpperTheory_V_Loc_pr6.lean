-- Prove2me | Theorems.hex_56.hex_69.Thm_UpperTheory_V_Loc_pr6
-- name    : UpperTheory.V.Loc.pr6
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T05:51:28.700282+00:00
-- url     : https://prove2.me/theorems/56695066-ee0f-5939-b818-0807e124cb21
-- title:
--   Loc: pr6
-- statement:
--   The Loc construction uses the pr6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/CrystallineTransferSurjection.lean#L70-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/CrystallineTransferSurjection.lean#L70-L97

import Definitions.hex_29.hex_cc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_LocalPublishedTheorems
import Definitions.hex_ce.hex_c7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_SnocZeroLastCoordinateLast
import Definitions.hex_b8.hex_1d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_DeformCr
import Definitions.hex_16.hex_d2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_Z1fDescAvg
import Definitions.hex_2b.hex_af.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_Z1fMap
import Definitions.hex_0f.hex_a5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_CrystallineTransferSurjection
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal TensorProduct Module UpperTheory.V.Loc Topology

theorem UpperTheory.V.Loc.pr6 :
    LocalPublishedTheorems → ∀ {l : ℕ} [Fact l.Prime] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (φ : G →* GQ l) (hφ : IsOpenEmbedding φ) {E : Type} [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E] [Algebra ℤ_[l] E] [IsScalarTower ℤ_[l] ℚ_[l] E] [TopologicalSpace E] [IsModuleTopology ℚ_[l] E] [IsTopologicalRing E] {Y : Type} [AddCommGroup Y] [Module E Y] [Module ℚ_[l] Y] [IsScalarTower ℚ_[l] E Y] [FiniteDimensional ℚ_[l] Y] [TopologicalSpace Y] [IsModuleTopology ℚ_[l] Y] [IsTopologicalAddGroup Y] [ContinuousConstSMul E Y] (ρ : Representation E G Y), ContAction ρ → ∀ y ∈ Z1 ρ, ∀ (H : Subgroup G) [H.Normal], IsOpen (H : Set G) → ∀ {n : ℕ} (r : H →* GL (Fin n) E), Continuous (fun g => (r g : Matrix (Fin n) (Fin n) E)) → ∀ (ι : Y →ₗ[E] Matrix (Fin n) (Fin n) E) (p : Matrix (Fin n) (Fin n) E →ₗ[E] Y), (∀ x, p (ι x) = x) → (∀ (g : H) x, ι (ρ g x) = adGL r g (ι x)) → (∀ (g : H) X, p (adGL r g X) = ρ g (p X)) → ∀ r' : H →* GL (Fin n) (DualNumber E), (∀ (g : H) i j, (r' g : Matrix (Fin n) (Fin n) (DualNumber E)) i j = ⟨(r g : Matrix (Fin n) (Fin n) E) i j, (ι (y g) * (r g : Matrix (Fin n) (Fin n) E)) i j⟩) → ∀ (h : GL (Fin n) (DualNumber E)) (κ : Fin n → H →* (DualNumber E)ˣ) (w : Fin n → ℤ), UpperTri (conjGL h r') κ → StrictAnti w → (∀ i (g : H), φ g ∈ Iq l → κ i g = cycA l l (DualNumber E) (φ g) ^ w i) → (∀ i j, i < j → ∃ g : H, (κ i g : DualNumber E).fst ≠ (κ j g : DualNumber E).fst * (cycA l l E (φ g) : E)) → IsCr (φ.comp H.subtype) (colRep r) ∧ IsCr (φ.comp H.subtype) (colRep r') ∧ y ∈ UpperTheory.V.Loc.finiteCocycles φ ρ := by sorry
