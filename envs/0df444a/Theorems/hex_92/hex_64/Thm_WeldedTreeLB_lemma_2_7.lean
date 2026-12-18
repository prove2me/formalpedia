-- Prove2me | Theorems.hex_92.hex_64.Thm_WeldedTreeLB_lemma_2_7
-- name    : WeldedTreeLB.lemma_2_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:28:01.810864+00:00
-- url     : https://prove2.me/theorems/92647216-e9bf-52bd-9068-c108b7a72481
-- title:
--   Lemma 2.7 — forward sanitization: ‖(ciO^db − ciO̅)ψ‖ = ‖R_bad ψ‖ and the reachable bound (41)
-- statement:
--   (a) For all $N,M$, every encoding, workspace and joint vector $\psi$: $\|(\mathrm{ciO}^{db}-\overline{\mathrm{ciO}})\psi\|=\|R_{\mathrm{bad}}\psi\|$ (40).
--   (b) For every reachable-validity bound $\nu_{\mathrm{perm}}$, all $N<M$ and $t<M$: if $\psi$ is a state reached by an ordinary compressed-permutation circuit on $[M]$ using at most $r$ calls (with the next query prepared) whose database has size at most $t$, then $\|(\mathrm{ciO}-\overline{\mathrm{ciO}})\psi\|\le\nu_{\mathrm{perm}}(r,M)+4\sqrt{2N/(M-t)}$ (41).
--   (c) After $t<M$ ordinary injection queries one may take $r=2t$: for the state $\psi_t$ of any algorithm after $t$ queries to $\mathrm{ciO}$ from the empty database, $\|(\mathrm{ciO}-\overline{\mathrm{ciO}})\psi_t\|\le\nu_{\mathrm{perm}}(2t,M)+4\sqrt{2N/(M-t)}$.
--
--   Differences from the source:
--   - generalization: elements of [M] have "fixed distinct bit-string encodings" (p. 5) → the statement holds for every injective encoding enc : [M] ↪ {0,1}^k; reason: a fixed encoding is one instance of the quantifier
--   - reading: ν_perm, "a nondecreasing bound on ‖(1 − Π̄)|ψ⟩‖ for normalized states reached after at most r ordinary permutation queries, with the next query prepared" (p. 9) → IsReachValidityBound nu: monotone in r, and ‖ψ − Π̄ψ‖ ≤ nu r L for every state run U cpO (init ⊗ |∅⟩) j with j ≤ r, over any workspace and encoding; reason: literal reading; a circuit using another register for its permutation queries is equivalent after register swaps absorbed in the unitaries
--   - reading: "its database has size at most t" → ψ vanishes on databases of size > t; reason: literal
--   - reading: "after t ordinary injection queries we may take r = 2t" → clause (c) states (41) with r = 2t directly for the state after t queries to ciO; reason: the ciO circuit is a compressed-permutation circuit with two calls per query and a temporary register returned to zero; stating the bound avoids typing the temporary register
-- source:
--   Carolan, Childs, Coudron, Gilani, A quantum lower bound for path finding in welded trees, arXiv:2609.26712v1, Lemma 2.7, p. 10

import Mathlib
import Definitions.hex_99.hex_b4.Def_WeldedTreeLB_Basic
import Definitions.hex_48.hex_7b.Def_WeldedTreeLB_CompPerm
import Definitions.hex_80.hex_74.Def_WeldedTreeLB_Injective

namespace WeldedTreeLB

/-- **Lemma 2.7** (Forward sanitization; arXiv:2609.26712v1, Lemma 2.7, p. 10, eqs. (40), (41)).
(a) For every joint state vector `ψ` (query registers, workspace, database),
`‖(ciO^db − ciO̅)ψ‖ = ‖R_bad ψ‖`. (b) For every reachable-validity bound `ν_perm`, if `ψ` is a
state reached by an ordinary compressed-permutation circuit on `[M]` using at most `r` calls to the
extending permutation, and its database has size at most `t < M`, then
`‖(ciO − ciO̅)ψ‖ ≤ ν_perm(r, M) + 4√(2N/(M − t))`. (c) After `t < M` ordinary injection queries one
may take `r = 2t`: the state `ψ_t` of any algorithm after `t` queries to `ciO` satisfies
`‖(ciO − ciO̅)ψ_t‖ ≤ ν_perm(2t, M) + 4√(2N/(M − t))`. -/
theorem lemma_2_7 :
    (∀ (N M k : ℕ) (enc : Fin M ↪ Bits k) (W : Type) [Fintype W] [DecidableEq W]
        (ψ : Hil ((CPReg M k × W) × PPerm M)),
        ‖liftW (ciOdb N enc - ciObar N enc) ψ‖ = ‖liftW (Rbad (k := k) N) ψ‖) ∧
    (∀ (nu : ℕ → ℕ → ℝ), IsReachValidityBound nu →
      ∀ (N M k : ℕ) (enc : Fin M ↪ Bits k) (W : Type) [Fintype W] [DecidableEq W]
        (r t : ℕ) (ψ : Hil ((CPReg M k × W) × PPerm M)), N < M → t < M →
        IsReachedCP enc W r ψ → (∀ a : (CPReg M k × W) × PPerm M, t < dbSize a.2 → ψ a = 0) →
        ‖liftW (ciO N enc - ciObar N enc) ψ‖ ≤
          nu r M + 4 * Real.sqrt (2 * N / ((M : ℝ) - t))) ∧
    (∀ (nu : ℕ → ℕ → ℝ), IsReachValidityBound nu →
      ∀ (N M k : ℕ) (enc : Fin M ↪ Bits k) (W : Type) [Fintype W] [DecidableEq W]
        (init : Hil (CPReg M k × W)) (U : ℕ → Op (CPReg M k × W)) (t : ℕ), N < M → t < M →
        IsAlg init U →
        ‖liftW (ciO N enc - ciObar N enc) (ciOState N enc init U t)‖ ≤
          nu (2 * t) M + 4 * Real.sqrt (2 * N / ((M : ℝ) - t))) := by sorry

end WeldedTreeLB
