-- Prove2me | Theorems.hex_77.hex_b3.Thm_HumanAIProd_lemma_4_5
-- name    : HumanAIProd.lemma_4_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T20:50:21.141724+00:00
-- url     : https://prove2.me/theorems/77b36ac6-9fbc-51db-9984-7d2a5752f7cb
-- title:
--   Lemma 4.5 — effort and productivity for p(x) = min(1, βx), h = s + a
-- statement:
--   Let $p(x)=\min(1,\beta x)$, $h(s,a)=s+a$ and $c(e)=\gamma e$ with $\beta>\gamma>0$. For all $s,\bar a\ge0$ and $q\in[0,1]$, with $e^\star$ the largest maximizer:
--   - if $q\le\frac{\beta-\gamma}{\beta}$: $e^\star(s,\bar a,q)=(\frac1\beta-s)^+$ and $p^\star(s,\bar a,q)=1$;
--   - otherwise: $e^\star(s,\bar a,q)=(\frac1\beta-s-\bar a)^+$ and $p^\star(s,\bar a,q)=q+(1-q)\max(\min(1,\beta s),1-\beta\bar a)$.
--
--   Differences from the source:
--   none.
-- source:
--   Ali Aouad, Thodoris Lykouris and Huiying Zhong, Human-AI Productivity Paradoxes: Modeling the Interplay of Skill, Effort, and AI Assistance, arXiv:2605.11350v2, Lemma 4.5, p. 14

import Definitions.hex_b5.hex_e4.Def_HumanAIProd_Model

namespace HumanAIProd

/-- Lemma 4.5 (arXiv:2605.11350v2, p. 14). For `p(x) = min(1, βx)`, `h(s, a) = s + a` and
`c(e) = γe` with `β > γ > 0`, for all `s, ā ≥ 0` and `q ∈ [0, 1]`:
if `q ≤ (β − γ)/β` then `e⋆(s, ā, q) = (1/β − s)⁺` and `p⋆(s, ā, q) = 1`; otherwise
`e⋆(s, ā, q) = (1/β − s − ā)⁺` and `p⋆(s, ā, q) = q + (1 − q) max(min(1, βs), 1 − βā)`. -/
theorem lemma_4_5 (β γ : ℝ) (hγ : 0 < γ) (hβ : γ < β) (s abar q : ℝ) (hs : 0 ≤ s)
    (ha : 0 ≤ abar) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (q ≤ (β - γ) / β →
        effort (fun x => min 1 (β * x)) (fun s a => s + a) γ s abar q = max (1 / β - s) 0 ∧
          pstar (fun x => min 1 (β * x)) (fun s a => s + a) γ s abar q = 1) ∧
      ((β - γ) / β < q →
        effort (fun x => min 1 (β * x)) (fun s a => s + a) γ s abar q =
            max (1 / β - s - abar) 0 ∧
          pstar (fun x => min 1 (β * x)) (fun s a => s + a) γ s abar q =
            q + (1 - q) * max (min 1 (β * s)) (1 - β * abar)) := by sorry

end HumanAIProd
