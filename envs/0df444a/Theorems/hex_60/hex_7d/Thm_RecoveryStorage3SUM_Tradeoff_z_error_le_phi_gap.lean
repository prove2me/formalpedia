-- Prove2me | Theorems.hex_60.hex_7d.Thm_RecoveryStorage3SUM_Tradeoff_z_error_le_phi_gap
-- name    : RecoveryStorage3SUM.Tradeoff.z_error_le_phi_gap
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T19:00:29.264797+00:00
-- url     : https://prove2.me/theorems/607d781f-4af7-54b1-9ef8-9cec7da68dab
-- title:
--   Claims 4.9 + 5.1, quantitative: $0\le z_j(c)-\mathrm{count}(c)\le\Phi(c)-\widehat\Phi(c)$
-- statement:
--   The certification gap bounds the error of every run. This strengthens Claims 4.9 and 5.1 (pp.13, 15).
--
--   Fix a run and a target $c$, let $r=c\bmod p$, and let $\mathrm{cls}$ be the class of $r$. Let $\mathrm{out}\subseteq\mathrm{cls}$ be the output of $\mathrm{Recover}(r)$, and let $Q\subseteq\mathrm{cls}$ be the pairs of $A'\times B'$ in the class, so that $\mathrm{cong}(r)=|Q|$. Write
--   $$z=|Q|-\bigl|\{(a,b)\in\mathrm{out}\cap Q:\ a+b\ne c\}\bigr|,\qquad\mathrm{count}=\bigl|\{(a,b)\in Q:\ a+b=c\}\bigr|,$$
--   so that $z=z_j(c)$ and $\mathrm{count}=\mathrm{count}_{A'\times B'}(c)$. Let $\Phi(c)=\sum_{\mathrm{cls}}(a+b-c)^2$ and $\widehat\Phi(c)=\sum_{\mathrm{out}}(a+b-c)^2$. Then
--
--   $$0\ \le\ z_j(c)-\mathrm{count}_{A'\times B'}(c)\ \le\ \Phi(c)-\widehat\Phi(c).$$
--
--   This holds for every run, clean or not and certified or not. Claim 4.9 gives the left inequality. Claim 5.1 gives the case $\Phi(c)=\widehat\Phi(c)$, in which $z_j(c)$ is exact. The general statement shows that the integer gap $\Phi(c)-\widehat\Phi(c)$, computed by the check of Section 5.3, is an explicit error bar for $z_j(c)$ as an estimate of the number of representations of $c$.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 4.2, Claim 4.9 (z_j(c) >= count_{A'xB'}(c)), p.13, and Section 5.3, Claim 5.1 (Phi(c) >= Phi^(c), equality iff out contains every pair of the class whose sum differs from c), p.15; quantitative strengthening

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Error bound combining Claims 4.9 and 5.1, pp.13 and 15: let `cls` be the class of `r = c mod p`,
`out ⊆ cls` the output of `Recover(r)`, and `Q ⊆ cls` the pairs of `A' × B'` in the class (so
`cong(r) = |Q|`). For `z = |Q| - |{x ∈ out ∩ Q : x₁ + x₂ ≠ c}|` and
`count = |{x ∈ Q : x₁ + x₂ = c}|`, every run (clean or not) satisfies
`0 ≤ z - count ≤ Φ(c) - Φ̂(c)`: the certification gap bounds the error of `z_j(c)`. -/
theorem z_error_le_phi_gap (cls out Q : Finset (ℤ × ℤ)) (c : ℤ) (hout : out ⊆ cls) (hQ : Q ⊆ cls) :
    0 ≤ ((Q.card : ℤ) - ((out ∩ Q).filter (fun x => x.1 + x.2 ≠ c)).card) -
        (Q.filter (fun x => x.1 + x.2 = c)).card ∧
      ((Q.card : ℤ) - ((out ∩ Q).filter (fun x => x.1 + x.2 ≠ c)).card) -
          (Q.filter (fun x => x.1 + x.2 = c)).card ≤
        ∑ x ∈ cls, (x.1 + x.2 - c) ^ 2 - ∑ x ∈ out, (x.1 + x.2 - c) ^ 2 := by sorry

end RecoveryStorage3SUM.Tradeoff
