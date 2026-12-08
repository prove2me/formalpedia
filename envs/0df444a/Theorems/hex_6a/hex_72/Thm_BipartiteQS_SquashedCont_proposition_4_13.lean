-- Prove2me | Theorems.hex_6a.hex_72.Thm_BipartiteQS_SquashedCont_proposition_4_13
-- name    : BipartiteQS.SquashedCont.proposition_4_13
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:03:10.526907+00:00
-- url     : https://prove2.me/theorems/6a726c36-50bf-5a01-8f32-41ee6ca6f568
-- title:
--   Proposition 4.13 — squashed entanglement is asymptotically continuous near pure states (As Cont Pure)
-- statement:
--   Squashed entanglement $E_{sq}(\rho_{AB})=\inf\tfrac12 I(A;B|E)$ (infimum over all extensions $\rho_{ABE}$ with $E$ of finite, unbounded dimension; $I(A;B|E)=S(AE)+S(BE)-S(ABE)-S(E)$, logarithms to base 2) is asymptotically continuous near pure states: there are a constant $c\ge0$ and a nondecreasing function $c'(\epsilon)\ge0$ with $c'(\epsilon)\to0$ as $\epsilon\to0^+$ such that for all finite-dimensional $\mathcal H_A,\mathcal H_B$, every state $\rho$ on $\mathcal H_A\otimes\mathcal H_B$, every unit vector $|\psi\rangle\in\mathcal H_A\otimes\mathcal H_B$ and every $\epsilon$ with $\delta(\rho,|\psi\rangle\langle\psi|)\le\epsilon$,
--   $$|E_{sq}(\rho)-E_{sq}(|\psi\rangle\langle\psi|)|\le c\,\epsilon\log d+c'(\epsilon),\qquad d=\dim\mathcal H_A\otimes\mathcal H_B .$$
--   The constants $c,c'$ do not depend on the dimensions.
--
--   Differences from the source:
--   - reading: As Cont Pure (Table 3.2): constants c, c′ ≥ 0 with |E(ρ) − E(σ)| ≤ cε log d + c′ → constant c ≥ 0 and a nonnegative nondecreasing modulus c′(ε) with c′(ε) → 0 as ε → 0⁺; reason: with a fixed constant c′ the property allows an error c′ at every ε and is no continuity statement; the proof of Proposition 4.13 gives a vanishing modulus ("S(AB)_ρ ≤ δ log d, for some δ ≡ δ(ε)"); since every trace distance is ≤ 1, monotone c′ implies the printed form with constant c′(1)
--   - reading: d in c ε log d (not defined in Table 3.2) → d = |A|·|B| = dim H_A ⊗ H_B; reason: the proof applies Fannes' inequality to S(AB)_ρ, a state on H_A ⊗ H_B
--   - encoding: there is c, c′ … for all ρ, σ = |ψ⟩⟨ψ| → ∃ c, c′ chosen before the local types A, B : Type; σ = pureDensity ψ with ‖ψ‖ = 1; reason: the constants of an entanglement-measure property are uniform in the dimension; every ℂ^d is ℂ^(Fin d), so Type suffices; same instances
--   - encoding: E_sq (Definition 4.1) → published Dependency50.P19.squashed (real sInf over extensions on (A×B)×Fin e, e > 0); reason: same infimum; for states the set is nonempty and bounded below by 0, so sInf is the infimum
-- source:
--   Christandl, The Structure of Bipartite Quantum States (2006), arXiv:quant-ph/0604183v1, Proposition 4.13, p. 137

import Mathlib
import Definitions.hex_d2.hex_cd.Def_BipartiteQS_SquashedCont_Basic

namespace BipartiteQS.SquashedCont

/-- Proposition 4.13, p. 137: squashed entanglement is asymptotically continuous near pure
states (As Cont Pure, Table 3.2, read with a vanishing modulus `c′(ε)`). -/
theorem proposition_4_13 : IsAsContPure squashedFunctional := by sorry

end BipartiteQS.SquashedCont
