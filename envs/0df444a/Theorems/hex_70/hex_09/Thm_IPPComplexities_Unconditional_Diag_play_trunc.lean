-- Prove2me | Theorems.hex_70.hex_09.Thm_IPPComplexities_Unconditional_Diag_play_trunc
-- name    : IPPComplexities.Unconditional.Diag.play_trunc
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T18:53:49.865826+00:00
-- url     : https://prove2.me/theorems/70090bc2-118d-5289-8906-44655ef21074
-- title:
--   Truncating a plan below its run lengths does not change its runs
-- statement:
--   Let $s$ be an interaction plan of an IPP verifier (definition `IPPComplexities_Unconditional_interaction`), let $x$ be an input, $P$ a prover and $t$ a transcript prefix. For $d\in\mathbb N$ let $\mathrm{trunc}_d(s)$ be the plan obtained from $s$ by rejecting at depth $d$ (definition `IPPComplexities_Unconditional_DiagLaw`). If every outcome in the support of the run of $s$ against $P$ on $x$ uses at most $d$ queries plus communication bits, then
--
--   $$
--   \mathrm{play}(x,P,\mathrm{trunc}_d(s),t)=\mathrm{play}(x,P,s,t).
--   $$
--
--   Together with the bound on the depth of truncated plans, this allows the verifier of Theorem 1.1 to be assumed of bounded depth.
-- source:
--   Amit–Goldreich, On the Complexities of Interactive Proofs of Proximity, STOC 2027 submission #297, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/297.pdf, proof of Theorem 1.1 (pp. 8–9)

import Definitions.hex_3a.hex_13.Def_IPPComplexities_Unconditional_DiagLaw

namespace IPPComplexities.Unconditional.Diag

/-- Truncation below the actual cost of every supported run does not change the run. -/
theorem play_trunc {n : ℕ} (x : Input n) (P : Prover) (s : Plan n) (t : List Bool) (d : ℕ)
    (h : ∀ o ∈ (play x P s t).support, o.queries + o.communication ≤ d) :
    play x P (ptrunc d s) t = play x P s t := by sorry

end IPPComplexities.Unconditional.Diag
