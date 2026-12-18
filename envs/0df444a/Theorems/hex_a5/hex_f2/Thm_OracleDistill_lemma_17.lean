-- Prove2me | Theorems.hex_a5.hex_f2.Thm_OracleDistill_lemma_17
-- name    : OracleDistill.lemma_17
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:51:06.330605+00:00
-- url     : https://prove2.me/theorems/a5f204de-e1b2-5b20-ac9b-fed79ca1cf8f
-- title:
--   Lemma 17 — pfail ≤ 4n 2^{−n(2b(n)+E0)} + 2^{−nD(αseq‖peff)}
-- statement:
--   (Bound on the failure probability from the high-weight `Z` expectations; arXiv:2609.31596v1, Lemma 17, p. 52). Suppose the seed state satisfies the EOC (A2) for `r = ⌊αn⌋` errors with a constant `α ∈ (0, 1/2]`, and let `0 < p_eff ≤ min{α_seq, 1/2}`. Then `p_fail ≤ 4n 2^{−n(2b(n)+E₀)} + 2^{−nD(α_seq‖p_eff)}` (C22), where `E₀ = min_{λ∈[α,α_seq]} (D(λ‖p_eff) − H̄(λ))` equals `D(α‖p_eff) − H(α)` if `p_eff ≤ α²/(α² + (1−α)²)`, `D(α_seq‖p_eff) − H(α_seq)` if `p_eff ≥ α_seq²/(α_seq² + (1−α_seq)²)`, and `−log₂(1 + 2√(p_eff(1−p_eff)))` otherwise (C23). Standing assumptions of App. C (PDF 48): `α_seq ∈ (α, 1]`, `r_seq = ⌊α_seq n⌋`, `n ≥ 1/(α_seq − α)`; the seed is a unit vector and the test order is admissible.
--
--   Differences from the source:
--   - encoding: b(n) ∈ [0, ∞] with 2^{−∞} = 0; E₀ a minimum → bDecay and E0 in EReal; 2^{−x} is exp2neg (0 at +∞); E0 is an infimum (attained by Lemma 22); reason: extended values needed for b(n) = ∞; same instances
--   - encoding: standing assumptions of App. C: α_seq ∈ (α, 1], r_seq = ⌊α_seq n⌋, n ≥ 1/(α_seq − α); the seed is a state → binders hαs0, hαs1, hn, r_seq = ⌊α_seq n⌋, hΘ (unit vector), admissible order; reason: trap 19: the section preamble (PDF 48)
-- source:
--   R. Shen and S. Choi, Oracle Distillation, arXiv:2609.31596v1, Lemma 17, p. 52

import Mathlib
import Definitions.hex_1a.hex_0e.Def_OracleDistill_Channels
import Definitions.hex_84.hex_4d.Def_OracleDistill_Entropy
import Definitions.hex_31.hex_26.Def_OracleDistill_Stage2

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

namespace OracleDistill

attribute [local instance] Classical.propDecidable

/-- **Lemma 17** (Bound on the failure probability from the high-weight `Z` expectations;
arXiv:2609.31596v1, Lemma 17, p. 52). Suppose the seed state satisfies the EOC (A2) for `r = ⌊αn⌋`
errors with a constant `α ∈ (0, 1/2]`, and let `0 < p_eff ≤ min{α_seq, 1/2}`. Then
`p_fail ≤ 4n 2^{−n(2b(n)+E₀)} + 2^{−nD(α_seq‖p_eff)}` (C22), where
`E₀ = min_{λ∈[α,α_seq]} (D(λ‖p_eff) − H̄(λ))` equals `D(α‖p_eff) − H(α)` if
`p_eff ≤ α²/(α² + (1−α)²)`, `D(α_seq‖p_eff) − H(α_seq)` if `p_eff ≥ α_seq²/(α_seq² + (1−α_seq)²)`,
and `−log₂(1 + 2√(p_eff(1−p_eff)))` otherwise (C23).
Standing assumptions of App. C (PDF 48): `α_seq ∈ (α, 1]`, `r_seq = ⌊α_seq n⌋`,
`n ≥ 1/(α_seq − α)`; the seed is a unit vector and the test order is admissible. -/
theorem lemma_17 {n : ℕ} (α αseq : ℝ) (hα0 : 0 < α) (hα1 : α ≤ 1 / 2) (hαs0 : α < αseq)
    (hαs1 : αseq ≤ 1) (hn : 1 / (αseq - α) ≤ (n : ℝ)) (Θs : Bits n → ℂ) (hΘ : IsUnitVec Θs)
    (hEOC : EOC Θs (Nat.floor (α * n))) (ord : List (Bits n))
    (hord : AdmissibleOrder n (Nat.floor (αseq * n)) ord) (peff : ℝ) (hp0 : 0 < peff)
    (hp1 : peff ≤ min αseq (1 / 2)) :
    pfail Θs ord peff ≤
      4 * n * exp2neg ((n : EReal) * (2 * bDecay Θs (Nat.floor (α * n)) (Nat.floor (αseq * n)) +
        E0 peff α αseq)) + exp2neg ((n : EReal) * klB αseq peff) ∧
    E0 peff α αseq =
      (if peff ≤ α ^ 2 / (α ^ 2 + (1 - α) ^ 2) then klB α peff - ((H2 α : ℝ) : EReal)
      else if αseq ^ 2 / (αseq ^ 2 + (1 - αseq) ^ 2) ≤ peff then
        klB αseq peff - ((H2 αseq : ℝ) : EReal)
      else ((-Real.logb 2 (1 + 2 * Real.sqrt (peff * (1 - peff))) : ℝ) : EReal)) := by sorry

end OracleDistill
