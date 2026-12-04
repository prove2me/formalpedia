-- Prove2me | Theorems.hex_99.hex_52.Thm_CatalanHashing_Dynamic_graveyard_resident_buffer_storage
-- name    : CatalanHashing.Dynamic.graveyard_resident_buffer_storage
-- status  : Proved
-- author  : @ajhconway
-- created : 2026-12-03T14:41:41.488811+00:00
-- url     : https://prove2.me/theorems/99525872-9fb1-50f5-a3e2-ba45b26c5d11
-- title:
--   Physical storage for the immutable ARCH snapshot and the within-window insertion buffer
-- statement:
--   Implement the raw reader, updates, maintenance and rebuild on the prescribed interleaved array. At rebuild a word records the chosen separating seed; during the window the deletion lane encodes a unit-record placement of deleted residents. The insertion and immutable ARCH readers must return sound answers on each observed prefix, and finish after a full scan for all applicable keys. For eligible windows the raw insertion search has deadline $\beta$, and the raw ARCH lookup of an unrecorded key with no live insertion has deadline $F(\lfloor X/H\rfloor+1)$. Maintenance and updates satisfy the stated footprint and amortized estimates. The surrounding reader supplies all masked resident answers, including for deleted residents and externally colliding keys.
-- source:
--   An alternative resident-deletion encoding for the window construction in Conway, Komlós and Kuszmaul, Catalan Hashing: Efficient Linear Probing for Variable-Length Items, §8.2, https://arxiv.org/html/2611.05235v1#S8.SS2 . The deterministic polynomial seed selection is an additional argument.

import Definitions.hex_6a.hex_52.Def_CatalanHashing_Dynamic_ResidentOverlay

open MeasureTheory
open scoped NNReal ENNReal

namespace CatalanHashing.Dynamic

open BufferedRows WindowRouting WindowKernels WindowCharges ResidentOverlay

/-- Store the immutable resident array, the dynamic insertion buffer, and the encoded unit table of recorded deletions in the prescribed parallel lanes. -/
theorem graveyard_resident_buffer_storage :
    ∀ δ : ℝ, 0 < δ → ∃ A : ℝ≥0, ∃ L cw b cg F : ℕ, 4096 ≤ L ∧ 1 ≤ F ∧
      ∀ N : ℕ, 1 ≤ N → ∀ ε : ℝ, 0 < ε → ε < 1/2 → (L : ℝ) < ε*N →
      ∀ w : ℕ, (cw : ℝ) * Real.logb 2 N ≤ w →
      ∀ G S : ℕ, ∀ powG : (∃ k : ℕ, G = 2^k), 0 < S →
        64 * ⌈ε*N/L⌉₊ ≤ G → G ≤ 128 * ⌈ε*N/L⌉₊ →
        slots G S ≤ N → (1-ε)*N ≤ (1-ε/2)*(G*S : ℕ) →
        letI : NeZero G := ⟨by obtain ⟨k,rfl⟩ := powG; positivity⟩
        ∃ C : Core G S w b,
          let hm : 0 < slots G S := by
            unfold slots
            obtain ⟨k,rfl⟩ := powG
            positivity
          ∀ σ : List (Op w), Valid N ε σ →
            (∀ᵐ ω ∂(omegaMeasure w), ∀ i : Fin σ.length, ∀ k : Key w, σ[i] = .query k →
              rawAt C ⌈1/ε⌉₊ hm ⌈ε*N/L⌉₊ (globalAllowance N cg) σ ω i k) ∧
            ∀ e : ℕ, let I := windowIndices ⌈ε*N/L⌉₊ σ e
              64 * (∑ i ∈ I, σ[i].rebuildWords) ≤ G →
              ∃ a u β : Fin σ.length → Omega w → ℕ,
                (∀ᵐ ω ∂(omegaMeasure w), ∀ i ∈ I,
                  ω ∉ bad N (keys (stateAt ⌈ε*N/L⌉₊ σ i.val).base) →
                    rawCostAt C ⌈1/ε⌉₊ hm ⌈ε*N/L⌉₊ (globalAllowance N cg) σ ω i
                      (a i ω) (u i ω) (β i ω)
                      F) ∧
                (∫⁻ ω, ∑ i ∈ I,
                  (goodCharge N (keys (stateAt ⌈ε*N/L⌉₊ σ i).base) ω
                    (a i ω + 1 + ⌈1/ε⌉₊ * (u i ω + β i ω + 1)) : ℝ≥0∞) ∂(omegaMeasure w)) ≤
                  (A : ℝ≥0∞) * ∑ i ∈ I, ENNReal.ofReal (budget ε δ (liveBefore σ i) σ[i]) := by sorry

end CatalanHashing.Dynamic
