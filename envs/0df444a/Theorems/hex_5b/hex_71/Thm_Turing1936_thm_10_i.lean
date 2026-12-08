-- Prove2me | Theorems.hex_5b.hex_71.Thm_Turing1936_thm_10_i
-- name    : Turing1936.thm_10_i
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:25:50.235702+00:00
-- url     : https://prove2.me/theorems/5b716607-2e45-5a64-a0f9-23eea12ad6d3
-- title:
--   §10 theorem (i) — computable functions of computable functions are computable
-- statement:
--   (a) If $\varphi,\psi$ are computable functions of an integral variable, $n\mapsto\varphi(\psi(n))$ is computable. (b) If $f,g$ are computable functions of a computable variable, $\alpha\mapsto f(g(\alpha))$ is a computable function of a computable variable.
--
--   Differences from the source:
--   - reading: computable function of a computable variable (§10, p. 255) → IsCompFnCV f: a computable φ (first definition) with satisfactory values at satisfactory arguments and f(αₙ) = α_{φ(n)} for every satisfactory n; reason: the paper's definition, with αₙ = tan(π(βₙ − ½)) (0 if βₙ ∈ {0,1}); values of f off the computable numbers are irrelevant
--   - reading: γ(α, n): the number of 1s between the n-th and (n+1)-th 0 of α, for n an integer → gammaFn, n = 0, 1, 2, …, the '0-th 0' being the start of α; reason: the paper does not say where n starts; with this convention every φ : ℕ → ℕ arises
--   - reading: 'of an integral or computable variable' → two clauses: (a) both functions of an integral variable, (b) both of a computable variable; reason: the two kinds of function the paper defines; mixed compositions need 'computable-valued functions of an integral variable', which are not defined
--   - reading: a-machine of §§1–2 (tape, scanned square, table; 'prints') → table in standard form (N1)–(N3) as a list of lines qᵢSⱼSₖXqₘ (at most one per (qᵢ,Sⱼ)), tape squares indexed by ℕ, start on square 0 in q₁, a missing line or a left move on square 0 is no possible move, a line prints Sₖ only when Sₖ ≠ Sⱼ; reason: §5 puts every table in this form and writes 'no printing' as PSⱼ; §11 numbers the squares u, u′, u″, … from the start square; the paper never fixes the tape's left end
-- source:
--   Turing, Proc. London Math. Soc. (2) 42, §10 theorem (i), p. 255

import Mathlib
import Definitions.hex_56.hex_bb.Def_Turing1936_Analysis

/-!
# Turing (1936/37): `Turing1936.thm_10_i`

A. M. Turing, *On computable numbers, with an application to the Entscheidungsproblem*,
Proc. London Math. Soc. (2) 42 (1937) 230–265; *A Correction*, (2) 43 (1937) 544–546.
-/

namespace Turing1936

/-- §10 theorem (i) (p. 255): a computable function of a computable function of an integral or
computable variable is computable. (a) If `φ`, `ψ` are computable functions of an integral
variable, so is `n ↦ φ(ψ(n))`; (b) if `f`, `g` are computable functions of a computable variable,
so is `α ↦ f(g(α))`. -/
theorem thm_10_i :
    (∀ φ ψ : ℕ → ℕ, CompFn φ → CompFn ψ → CompFn (fun n => φ (ψ n))) ∧
    (∀ f g : ℝ → ℝ, IsCompFnCV f → IsCompFnCV g → IsCompFnCV (fun x => f (g x))) := by sorry

end Turing1936
