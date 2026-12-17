-- Prove2me | Theorems.hex_a2.hex_15.Thm_ContractMechDesigner_lemma_C_18
-- name    : ContractMechDesigner.lemma_C_18
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T19:20:30.539323+00:00
-- url     : https://prove2.me/theorems/a2150e35-f0ff-5067-9bde-4d54edbf7923
-- title:
--   Lemma C.18 (corrected: both benchmark ratios bounded by $s/\ell$) — $U_{\mathrm{fb}}(s)/U_{\mathrm{fb}}(\ell)\ge s/\ell$ and $U_{\mathrm{sb}}(s)/U_{\mathrm{sb}}(\ell)\ge s/\ell$
-- statement:
--   For $s\le\ell$ and a regular contribution law $F$ (Assumption 2.3, carried by $(-\infty,r]$): $s\,U_{\mathrm{fb}}(\ell)\le\ell\,U_{\mathrm{fb}}(s)$ and $s\,U_{\mathrm{sb}}(\ell)\le\ell\,U_{\mathrm{sb}}(s)$.
--
--   Differences from the source:
--   - correction: $\frac{U_{\mathrm{fb}}(s)}{U_{\mathrm{fb}}(\ell)}\ge\frac{U_{\mathrm{sb}}(s)}{U_{\mathrm{sb}}(\ell)}\ge\frac s\ell$ → $\frac{U_{\mathrm{fb}}(s)}{U_{\mathrm{fb}}(\ell)}\ge\frac s\ell$ and $\frac{U_{\mathrm{sb}}(s)}{U_{\mathrm{sb}}(\ell)}\ge\frac s\ell$; reason: the first link is false: an atomless regular law on $[1,30]$ with concave virtual value gives $U_{\mathrm{fb}}(5)U_{\mathrm{sb}}(60)\approx0.918\,U_{\mathrm{sb}}(5)U_{\mathrm{fb}}(60)$ (`DISPROOF.md` §7); the proof's $U_{\mathrm{sb}}(n)=\int_0^\infty\phi(1-F^n)$ is not the benchmark; the proof of Theorem 6.1 uses only $U_{\mathrm{fb}}(s)/U_{\mathrm{fb}}(\ell)\ge s/\ell$ (p. 52)
--   - encoding: ratios → cross-multiplied inequalities; reason: no division by zero
--   - correction: Definition 4.2: $U_{\mathrm{fb}}=\mathbb E[\max_i w_i]$ → $U_{\mathrm{fb}}=\mathbb E[(w_{\max})^+]$ (`firstBest`); reason: the sentence after Definition 4.2 (p. 18) and every proof (pp. 38, 40, 44, 47) use $\mathbb E[(w_{\max})^+]$; the two differ when contributions can be negative
--   - reading: any regular $F$ → $F$ satisfying Assumption 2.3 with $F(r,\infty)=0$; reason: contributions are $r-c$ with $c\ge0$ (Section 6 setting); this keeps both benchmarks finite expectations
-- source:
--   Bai, Feng, Liu, Ma and Xiao, Contracting with a Mechanism Designer, arXiv:2507.12054v2, Lemma C.18, p. 50 (PDF 51)

import Mathlib
import Definitions.hex_47.hex_5f.Def_ContractMechDesigner_SingleItem
import Definitions.hex_36.hex_a1.Def_ContractMechDesigner_Benchmarks

open MeasureTheory ProbabilityTheory Set

namespace ContractMechDesigner

/-- Bai, Feng, Liu, Ma and Xiao, *Contracting with a Mechanism Designer*, arXiv:2507.12054v2,
Lemma C.18, p. 50 (PDF 51) (corrected: both benchmark ratios bounded by `s/ℓ`): for
`s, ℓ ∈ ℕ` with `s ≤ ℓ` and a regular contribution law `F`, `U_fb(s)/U_fb(ℓ) ≥ s/ℓ` and
`U_sb(s)/U_sb(ℓ) ≥ s/ℓ`.

**Formalization Note.** The page states the chain `U_fb(s)/U_fb(ℓ) ≥ U_sb(s)/U_sb(ℓ) ≥ s/ℓ`. Its
first link is false (an atomless regular law on `[1, 30]` with concave virtual value gives
`U_fb(5)U_sb(60) ≈ 0.918 · U_sb(5)U_fb(60)`; see `DISPROOF.md`); the proof writes
`U_sb(n) = ∫_0^∞ ϕ(z)(1 − F^n(z)) dz`, which is not the second-best benchmark. The corrected
statement keeps the second link and replaces the first by `U_fb(s)/U_fb(ℓ) ≥ s/ℓ`, which is what the
proof of Theorem 6.1 uses (p. 52). Ratios are cross-multiplied. `F` satisfies Assumption 2.3 and is
carried by `(−∞, r]` (contributions are `r − c` with `c ≥ 0`). -/
theorem lemma_C_18 (r : ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : Assumption23 μ)
    (hr : μ (Ioi r) = 0) (s ℓ : ℕ) (hsℓ : s ≤ ℓ) :
    (s : ℝ) * firstBest μ ℓ ≤ (ℓ : ℝ) * firstBest μ s ∧
      (s : ℝ) * secondBest μ ℓ ≤ (ℓ : ℝ) * secondBest μ s := by sorry

end ContractMechDesigner
