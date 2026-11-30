-- Prove2me | Theorems.hex_7b.hex_8d.Thm_P2M_GroundTheory_Heights__Heights_VerticalPointSurjective_le_of_minimal_prime_over_coord_43e858181642
-- name    : P2M_GroundTheory_Heights__Heights_VerticalPointSurjective_le_of_minimal_prime_over_coord_43e858181642
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:37:19.918191+00:00
-- url     : https://prove2.me/theorems/7b8db0de-2acb-565f-96d6-13f29b13fdb6
-- title:
--   P2 M Ground Theory Heights  Heights Vertical Point Surjective le of minimal prime over coord 43e858181642: P2 M Ground Theory Heights  Heights Vertical Point Surjective le of minimal prime over coord
-- statement:
--   The P2 M Ground Theory Heights  Heights Vertical Point Surjective le of minimal prime over coord 43e858181642 construction uses the P2 M Ground Theory Heights  Heights Vertical Point Surjective le of minimal prime over coord 43e858181642 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PVertPointSurj.lean#L142-L227
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PVertPointSurj.lean#L142-L227

import Mathlib
import Definitions.hex_5f.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsVertPointLengthSteps
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_65.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionBounded
import Definitions.hex_53.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PVertPointSurj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.VerticalPointSurjective
variable {T : Type} [Fintype T]
variable {K' : Type} [Field K']

theorem P2M_GroundTheory_Heights__Heights_VerticalPointSurjective_le_of_minimal_prime_over_coord_43e858181642 (y : (Σ _ : Unit, T) → K') (t : T) (ht : y ⟨(), t⟩ ≠ 0)
    (hfin : Module.Finite ℤ (curveRing y)) (m : Ideal (curveRing y)) (hm : m.IsMaximal)
    (W Q : Ideal (MRing (fun _ : Unit => T))) (hQ : Q.IsPrime) (hPQ : mCoordIdeal y ≤ Q) (hQW : Q ≤ W)
    (hXt : (X ⟨(), t⟩ : MRing (fun _ : Unit => T)) ∉ W)
    (hWB : ∀ {g : MRing (fun _ : Unit => T)} {d : ℕ} (c : curveRing y),
      IsMultiHomog g (fun _ => d) → aeval y g = (c : K') * y ⟨(), t⟩ ^ d → (g ∈ W ↔ c ∈ m))
    (hWfrac : ∀ {f : MRing (fun _ : Unit => T)} {n : ℕ}, IsMultiHomog f (fun _ => n) →
      f ∈ W → ∃ a' b' : curveRing y, a' ∈ m ∧ b' ∉ m ∧
        ((b' : curveRing y) : K') * aeval y f = (a' : K') * y ⟨(), t⟩ ^ n)
    (hWforms : IsMultiHomogIdeal W) {a b : curveRing y} (ha0 : a ≠ 0)
    {s : MRing (fun _ : Unit => T)} (hs : IsMultiHomog s (fun _ => 1)) (hsQ : s ∈ Q)
    (hbx : (b : K') * aeval y s = (a : K') * y ⟨(), t⟩) : W ≤ Q := by sorry

alias «GroundTheory».«Heights₂».«Heights».«VerticalPointSurjective».«le_of_minimal_prime_over_coord» := P2M_GroundTheory_Heights__Heights_VerticalPointSurjective_le_of_minimal_prime_over_coord_43e858181642
