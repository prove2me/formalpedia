-- Prove2me | Theorems.hex_d7.hex_ce.Thm_UnitaryProducts_Paper_entry_truncation_bounds
-- name    : UnitaryProducts.Paper.entry_truncation_bounds
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:19:32.947572+00:00
-- url     : https://prove2.me/theorems/d7ce028f-52f4-503a-a504-01ddb874b4ad
-- title:
--   Paper: entry truncation bounds
-- statement:
--   Supporting bounds for **Example 3.2** (bits). The numbered paper statement has
--   (i) oddness and (ii) the operator-norm bound. The componentwise and max-entry estimates
--   are intermediate steps in its proof, together with fixed-point and zero-entry facts.
--
--   `(truncation k).1` is the sign/floor bit map and `(truncation k).2.2.1 A` its entrywise
--   matrix action. The final conjunct bounds every Hermitian error with `RowSparse s`;
--   the paper uses the largest changed-entry count over the path for `s`, including `s = 0`.
--   The preceding max-entry bound is `(sparsity 1 (A - …)).2 ≤ √2 * (2^k)⁻¹`, independent
--   of the dummy `1`. Neither this auxiliary norm nor fixed-point classification is a
--   separate part of the current example. No positive-dimension hypothesis is needed.
--
--   Conjuncts in order: (1) oddness and fixed points x = m/2^k; dyadic entries are unchanged.
--   (2) At every t in [0,T], both components of each entry change by at most 2^(-k).
--   (3) Hermiticity, preservation of zero entries, and the max-entry error bound
--   (the second component of `sparsity` is the max-entry norm).
--   (4) The paper's operator-norm bound, with s nonzeros per row of the error matrix.
--
--   The scalar and entry estimates come from `truncation_bits`; the Schur test applied
--   to the Hermitian error gives the operator-norm bound. The paper-proof head
--   `PaperProof.ex_truncation_bits` follows the paper's proof directly.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Paper/FineStepBounds.lean#L231-L250
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Paper/FineStepBounds.lean#L231-L250

module
public import Definitions.hex_60.hex_9e.Def_UnitaryProducts_Paper_Preliminaries
public import Definitions.hex_fc.hex_d3.Def_UnitaryProducts_Paper_FineStepBounds
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology ENNReal
open Complex Set MeasureTheory Filter
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
omit [NeZero d]

theorem UnitaryProducts.Paper.entry_truncation_bounds (k : ℕ) :
    ((∀ x, (truncation (d := d) k).1 (-x) = -(truncation (d := d) k).1 x) ∧
      ∀ x, (truncation (d := d) k).1 x = x ↔ ∃ m : ℤ, x = m / 2 ^ k) ∧
    (∀ (H : ℝ → 𝕄) (T : ℝ), ∀ t ∈ Icc 0 T, ∀ i j,
      |UnitaryProducts.truncBits k (H t i j).re-(H t i j).re| ≤ ((2:ℝ)^k)⁻¹ ∧
      |UnitaryProducts.truncBits k (H t i j).im-(H t i j).im| ≤ ((2:ℝ)^k)⁻¹) ∧
    (∀ (A : 𝕄), A.IsHermitian →
      ((truncation k).2.2.1 A).IsHermitian ∧
      (∀ i j, A i j = 0 → (truncation k).2.2.1 A i j = 0) ∧
      (sparsity 1 (A-(truncation k).2.2.1 A)).2 ≤
        Real.sqrt 2 * ((2 : ℝ)^k)⁻¹) ∧
    (∀ (A : 𝕄) (s : ℕ), A.IsHermitian →
      UnitaryProducts.RowSparse s (A-(truncation k).2.2.1 A) →
      ‖A-(truncation k).2.2.1 A‖ ≤ Real.sqrt 2*s*((2:ℝ)^k)⁻¹) := by sorry
