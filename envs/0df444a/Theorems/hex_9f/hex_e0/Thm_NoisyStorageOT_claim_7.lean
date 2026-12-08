-- Prove2me | Theorems.hex_9f.hex_e0.Thm_NoisyStorageOT_claim_7
-- name    : NoisyStorageOT.claim_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:38:44.463338+00:00
-- url     : https://prove2.me/theorems/9fe0d8b9-d53a-53fc-9c26-ffe3432982e7
-- title:
--   Claim 7 (corrected at $r=1/\sqrt2$ and in scaling): maximizers of $C$ are $cI$ for $r>1/\sqrt2$ and $\propto|\varphi\rangle\langle\varphi|$, $|\varphi\rangle=g|0\rangle_B$, for $r<1/\sqrt2$
-- statement:
--   Let $r\in[0,1]$ and $|\varphi_g\rangle=g(\cos(\pi/8)|0\rangle+\sin(\pi/8)|1\rangle)$, $g\in\{I,X,Z,XZ\}$. Every maximizer $F$ of $C$ over $F\succeq0$, $\mathrm{Tr}F^2=\tfrac12$ satisfies:
--
--   1. if $r>1/\sqrt2$, then $F=cI$ for some $c\in\mathbb R$;
--   2. if $r<1/\sqrt2$, then $F=c|\varphi_g\rangle\langle\varphi_g|$ for some $c>0$ and $g\in G$ (the constraint forces $c=1/\sqrt2$);
--   3. if $r=1/\sqrt2$, then $F$ has one of these two forms.
--
--   Moreover, at $r=1/\sqrt2$ both $I/2$ and $|0\rangle_B\langle0|_B/\sqrt2$ are maximizers.
--
--   Differences from the source:
--   - reading: depolarizing parameter $r$, range not restated → $0\le r\le1$; reason: standing assumption of the depolarizing example (p. 4): $\mathcal N(\rho)=r\rho+(1-r)I/2$ with $r\in[0,1]$
--   - reading: "Let $F$ be the operator that maximizes $C(F)$" → every maximizer of $C$ over $F\succeq0$, $\mathrm{Tr}F^2=\tfrac12$; reason: as in Claims 5-6
--   - correction: $F=|\varphi\rangle\langle\varphi|$ for $r<1/\sqrt2$ → $F=c|\varphi\rangle\langle\varphi|$ with $c>0$; reason: $|\varphi\rangle\langle\varphi|$ violates the constraint $\mathrm{Tr}F^2=\tfrac12$ under which $C$ is maximized; the rank-one maximizer is $|\varphi\rangle\langle\varphi|/\sqrt2$ (the proof's peak $\alpha=0$, $\beta=\sqrt{1/2-\alpha^2}=1/\sqrt2$ in (B2), p. 13)
--   - correction: $F=cI$ for $r\ge1/\sqrt2$ → $F=cI$ for $r>1/\sqrt2$; at $r=1/\sqrt2$ either form, and both forms maximize; reason: at $r=1/\sqrt2$ the proof's two peaks have equal height ($h(0,r)^2=2=4r^2=h(1/2,r)^2$), so $|0\rangle_B\langle0|_B/\sqrt2$ is a maximizer that is not $cI$, refuting 'every maximizer is $cI$' at $r=1/\sqrt2$; Theorem 2's two branches agree there ($C=1/\sqrt2$ for both)
-- source:
--   Wehner, Schaffner, Terhal, Cryptography from Noisy Storage, arXiv:0711.2895v3, Claim 7 (proof of Theorem 2)

import Mathlib
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Definitions.hex_40.hex_39.Def_NoisyStorageOT_BB84
import Definitions.hex_9e.hex_4c.Def_NoisyStorageOT_Depolarizing
import Definitions.hex_d7.hex_03.Def_NoisyStorageOT_AppendixB

/-!
# NoisyStorageOT.claim_7

Wehner, Schaffner, Terhal, *Cryptography from Noisy Storage*, arXiv:0711.2895v3.

Claim 7 (Appendix B, p. 13).

"Claim 7 Let `F` be the operator that maximizes `C(F)`. Then `F = cI` (for some `c ∈ ℝ`) for
`r ≥ 1/√2`, and `F = |φ⟩⟨φ|` for `r < 1/√2`, where `|φ⟩ = g(cos(π/8)|0⟩ + sin(π/8)|1⟩)`, for some
`g ∈ {I, X, Z, XZ}`."

Corrected (see the item's differences): every maximizer is `cI` for `r > 1/√2`, a positive multiple
of `|φ⟩⟨φ|` for `r < 1/√2` (under `Tr F² = 1/2` the multiple is `1/√2`), one of the two forms at
`r = 1/√2`, and at `r = 1/√2` both `I/2` and `|0⟩_B⟨0|_B/√2` are maximizers.
-/

open Matrix
open scoped Kronecker ComplexOrder

namespace NoisyStorageOT

theorem claim_7 (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (∀ F : Matrix (Fin 2) (Fin 2) ℂ, IsMaximizerC r F →
      (1 / Real.sqrt 2 < r → ∃ c : ℝ, F = (c : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∧
      (r < 1 / Real.sqrt 2 → ∃ (c : ℝ) (j : Fin 4), 0 < c ∧
        F = (c : ℂ) • ketbra (pauliG j *ᵥ breidbart0)) ∧
      (r = 1 / Real.sqrt 2 → (∃ c : ℝ, F = (c : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∨
        ∃ (c : ℝ) (j : Fin 4), 0 < c ∧ F = (c : ℂ) • ketbra (pauliG j *ᵥ breidbart0))) ∧
    (r = 1 / Real.sqrt 2 →
      IsMaximizerC r ((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∧
      IsMaximizerC r (((1 / Real.sqrt 2 : ℝ) : ℂ) • ketbra breidbart0)) := by sorry

end NoisyStorageOT
