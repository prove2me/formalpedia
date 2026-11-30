-- Prove2me | Theorems.hex_8a.hex_e3.Thm_UpperTheory_V_Fr_of_form
-- name    : UpperTheory.V.Fr.of_form
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T14:01:26.736137+00:00
-- url     : https://prove2.me/theorems/8ae3f5d3-1563-5d00-9839-0e401a90b953
-- title:
--   Fr: of form
-- statement:
--   The Fr construction uses the of form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/FrobeniusSmoothVectors/OfForm.lean#L223-L359
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/FrobeniusSmoothVectors/OfForm.lean#L223-L359

import Definitions.hex_f0.hex_a5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_Integral
import Definitions.hex_f4.hex_25.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_Imports
import Definitions.hex_ab.hex_cc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_SqrtOneAdd
import Definitions.hex_b8.hex_53.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_OfForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Alg UpperTheory.V.U3 UpperTheory.V.Fr

theorem UpperTheory.V.Fr.of_form :
    ∀ {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [IsCoef l O] {F : Frame l (ResidueField O)} {C₀ : ℕ} {n : ℕ}, F.Ok C₀ → (n = 2 ∨ n = 3) → ∀ (C : Type) [CommRing C] [Algebra O C] [IsCO O C] (K : Type) [Field K] [IsAlgClosed K] [Algebra C K], Function.Injective (algebraMap C K) → ∀ (r : F.G0 →* Matrix (Fin n) (Fin n) K) (Q : Matrix (Fin n) (Fin n) K) (t : F.G0 → C) (χ : ∀ v, Fin n → F.Gv v →* Cˣ), IsUnit Q → Qᵀ = Q → (∀ g, (r g)ᵀ * Q * r (F.conj g) = Q) → IsTr O F n t → (∀ g, algebraMap C K (t g) = (r g).trace) → IsPsi O F n (fun v i g => (χ v i g : C)) → (∀ v g, ordProd (fun s => r (F.loc0 v s)) (fun i s => algebraMap C K (χ v i s)) g = 0) → ∃ (ρ : NRep F n K) (h : GL (Fin n) K), (∀ g, ρ.r g = h * r g * h⁻¹) ∧ (∀ v i g, (ρ.ψ v i g : K) = algebraMap C K (χ v i g)) ∧ Integral O C ρ := by sorry
