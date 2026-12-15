-- Prove2me | Theorems.hex_9f.hex_69.Thm_OAI_NumberTheory_Transcendence_PadicLogarithms_grossKuzmin_localNormLog
-- name    : OAI.NumberTheory.Transcendence.PadicLogarithms.grossKuzmin_localNormLog
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-14T17:38:34.900821+00:00
-- url     : https://prove2.me/theorems/9f69847f-6b00-51e9-bcce-3409efc67819
-- title:
--   Theorem 1.2(ii) — Gross–Kuz'min conjecture
-- statement:
--   OpenAI, p. 3: “**(ii) Gross–Kuz'min conjecture.** *The image of the map* $\mathcal{O}_F[1/p]^\times \otimes_{\mathbf{Z}} \mathbf{Q}_p \longrightarrow \mathbf{Q}_p^{S_p(F)}$, $u \longmapsto \big(\log_p N_{F_v/\mathbf{Q}_p}(u)\big)_{v \mid p}$ *is the hyperplane $\sum_{v \mid p} x_v = 0$. In particular, the map has rank $|S_p(F)| - 1$.*” (part of Theorem 1.2, “Let $F$ be a number field of signature $(r_1, r_2)$ and $p$ a prime.”)
--
--   The statement: let $F$ be a number field, $p$ a prime and `x : PrimeAbove F p → ℚ_[p]` a vector indexed by the primes of `𝓞 F` above $p$ (`PrimeAbove` of the bundle). For a unit `u` of the subring `Algebra.adjoin (𝓞 F) {(p : F)⁻¹}` (that is $\mathcal{O}_F[1/p]$) and such a prime `v`, the local variable logNorm u v is an element of `ℚ_[p]` whose image in `ℂ_[p]` equals the sum, over the ring homomorphisms $\sigma : F \to \mathbb{C}_p$ that induce `v` (those with $\|\sigma(a)\| < 1$ exactly for the $a \in \mathcal{O}_F$ lying in `v`), of `PadicComplex.log (σ u)`. Then `x` lies in the $\mathbb{Q}_p$-span of the vectors (logNorm u v)_v, over all such units `u`, if and only if the finite sum of the coordinates of `x` is zero.
--
--   *Formalization note.* The Lean differs from the printed sentence in these ways.
--   - The local norm logarithm $\log_p N_{F_v/\mathbf{Q}_p}(u)$ is expressed as the sum of $\log_p \sigma(u)$ over the embeddings $\sigma$ into $\mathbf{C}_p$ inducing $v$. The paper says on p. 11: “The sum of their logarithms is the logarithm of the local norm and belongs to $\mathbf{Q}_p$.” the local variable logNorm u v is the element of `ℚ_[p]` chosen by `Classical.epsilon` whose image in `ℂ_[p]` is that sum (it is an arbitrary element if there is none).
--   - The image of the map is stated through its span: the statement is that the $\mathbb{Q}_p$-span of the vectors for all units `u` is the sum-zero hyperplane, which is the printed image of the $\mathbb{Q}_p$-linear extension to $\mathcal{O}_F[1/p]^\times \otimes_{\mathbf{Z}} \mathbf{Q}_p$.
--   - The “In particular” clause about rank $|S_p(F)| - 1$ is not stated.
-- source:
--   OpenAI, The conjectures of Leopoldt and Gross–Kuz’min, OpenAI Math Release preprint, December 11, 2026, https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-conjectures-of-Leopoldt-and-Gross-Kuzmin-December-11-2026/paper.pdf, p. 3, Theorem 1.2(ii); Lean statement: OpenAI comparator challenge https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/ComparatorChallenges/PadicLogarithms.lean (result family 382), Apache License 2.0

import Definitions.hex_d8.hex_57.Def_PadicLogarithms

namespace OAI.NumberTheory.Transcendence.PadicLogarithms

open PadicComplex MvPolynomial

attribute [local instance 2000] Valued.completable

open NumberField

attribute [local instance 2000] AddCommGroup.toAddCommMonoid

open Classical in
theorem grossKuzmin_localNormLog (F : Type) [Field F] [NumberField F]
    (p : ℕ) [Fact p.Prime] (x : PrimeAbove F p → ℚ_[p]) :
    let logNorm (u : F) (v : PrimeAbove F p) : ℚ_[p] :=
      Classical.epsilon fun y =>
        algebraMap ℚ_[p] ℂ_[p] y =
          ∑ᶠ σ : F →+* ℂ_[p],
            if ∀ a : 𝓞 F, ‖σ (a : F)‖ < 1 ↔ a ∈ v.val.asIdeal then
              PadicComplex.log (σ u)
            else 0
    x ∈ Submodule.span ℚ_[p] (Set.range
      (fun u : (Algebra.adjoin (𝓞 F) {(p : F)⁻¹})ˣ => logNorm (u.val : F))) ↔
    ∑ᶠ v, x v = 0 := by
  sorry

end OAI.NumberTheory.Transcendence.PadicLogarithms
