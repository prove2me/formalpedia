-- Prove2me | Theorems.hex_51.hex_db.Thm_CEPolytopeHard_Red_build_correct
-- name    : CEPolytopeHard.Red.build_correct
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:22:45.254427+00:00
-- url     : https://prove2.me/theorems/51db89b3-7519-551e-b4a4-14635aad90d5
-- title:
--   The constructed game is valid and its correlated equilibria transfer to the lifted game
-- statement:
--   Let $C$ be a well-formed generalized circuit with fan-out two and $d\ge1$ nodes, $0<\tau<1/4$ rational, $p\ge(4\lambda/\tau)^2$ with $\lambda=\max(1,1/(2\tau))$, and $r,b,M\ge1$. The explicit game $G$ built from $C$ (players $x$, $y$ and $q=2p+1$ copies; strategy polytope the product of $rd$ copies of (13); utilities $(1+u)/3$ with the utilities $u$ of p.23 and the copy map $\tilde g$ expanded into monomials) satisfies:
--   1. $G$ is a valid multilinear polytope game (well formed, nonempty bounded polytopes, utilities in $[0,1]$ on the profile set) with $2p+3$ players;
--   2. its encoding length is at least $\mathrm{pad}+2$;
--   3. every $\epsilon$-correlated equilibrium $\nu$ of $G$ yields a $3\epsilon$-correlated equilibrium $\mu$ of the lifted game with utilities `gameUtility` and copy map `gtilde`, with $|\operatorname{supp}\mu|\le|\operatorname{supp}\nu|$, such that player $x$'s strategy in every supported profile of $\mu$ has, at coordinate $(\ell,i)$, the value of coordinate $\ell d+i$ of player $0$ in a supported profile of $\nu$.
--
--   This connects the encoded game of Theorem 4 with the analytic Claim 4.4.
-- source:
--   Anagnostides–Daskalakis–Farina–Golowich–Sandholm–Zhang, The Complexity of Correlated Equilibria Beyond Normal-Form Games, arXiv:2605.17665 (STOC 2027 submission #988), "The final construction", pp.22–23; Section 2.3, p.11 (validity)

import Mathlib
import Definitions.hex_4b.hex_94.Def_CEPolytopeHard_Red
import Definitions.hex_4b.hex_ee.Def_CEPolytopeHard_MLGame_Valid
import Definitions.hex_49.hex_d8.Def_CEPolytopeHard_IsApproxCE
import Definitions.hex_f2.hex_f5.Def_CEPolytopeHard_liftedGame
import Definitions.hex_fb.hex_7a.Def_CEPolytopeHard_gateMap
import Definitions.hex_52.hex_89.Def_CEPolytopeHard_gtilde

set_option autoImplicit false

namespace CEPolytopeHard.Red

/-- **The constructed game is a valid multilinear polytope game, and its correlated equilibria are
correlated equilibria of the lifted game** (Anagnostides–Daskalakis–Farina–Golowich–Sandholm–Zhang,
*The Complexity of Correlated Equilibria Beyond Normal-Form Games*, arXiv:2605.17665, "The final
construction", pp.22–23: "The game contains q + 2 players, each of whom has strategy set S. …
Each utility is multilinear and lies in [−1, 2]. Shifting and scaling would place the utilities
in [0, 1], changing the CE accuracy by only a constant factor").
For a well-formed fan-out-two circuit `C` with `d ≥ 1` nodes, `0 < τ < 1/4`, `p ≥ (4λ/τ)²`,
`r, b, M ≥ 1`, the explicit game `buildGame` (utilities `(1 + u)/3`, strategy polytope the
product of `r·d` copies of (13), `q = 2p + 1` copy players) is valid with `2p + 3` players and
encoding length at least `pad + 2`; every `ε`-correlated equilibrium `ν` of it yields a
`3ε`-correlated equilibrium `μ` of the lifted game (utilities `gameUtility` with copy map
`g̃ = gtilde`) with no larger support, whose player-`x` strategies are read off coordinates
`ℓ·d + i` of player `0` of supported profiles of `ν`. -/
theorem build_correct (τ : ℚ) (hτ0 : 0 < τ) (hτ1 : τ < 1 / 4) (p : ℕ)
    (hp : (4 * lam (τ : ℝ) / τ) ^ 2 ≤ (p : ℝ)) (r m b M pad : ℕ) (hr : 1 ≤ r) (hb : 1 ≤ b)
    (hM : 1 ≤ M) (C : GCircuit) (hwf : C.WellFormed) (hfo : C.FanOutTwo) (hd : 1 ≤ C.d) :
    (buildGame τ p r C.d m b M pad C.gates).Valid ∧
    (buildGame τ p r C.d m b M pad C.gates).n = 2 * p + 3 ∧
    pad + 2 ≤ (buildGame τ p r C.d m b M pad C.gates).encode.length ∧
    ∀ (ε : ℝ) (ν : (buildGame τ p r C.d m b M pad C.gates).Profile →₀ ℝ),
      IsApproxCE (buildGame τ p r C.d m b M pad C.gates).strategySet
        (buildGame τ p r C.d m b M pad C.gates).utility ε ν →
      ∃ μ : (Role (2 * p + 1) → LStrat (Fin r × Fin C.d) m) →₀ ℝ,
        IsApproxCE (E := fun _ : Role (2 * p + 1) => LStrat (Fin r × Fin C.d) m)
          (fun _ => LStratSet (Fin r × Fin C.d) m)
          (gameUtility m (2 * p + 1) (M : ℝ) (gtilde (τ : ℝ) p C b)) (3 * ε) μ ∧
        μ.support.card ≤ ν.support.card ∧
        ∀ s ∈ μ.support, ∃ x ∈ ν.support, ∀ (ℓ : Fin r) (i : Fin C.d),
          projX (s none) (ℓ, i) = (buildGame τ p r C.d m b M pad C.gates).coord x
            (0, ℓ.val * C.d + i.val) := by sorry

end CEPolytopeHard.Red
