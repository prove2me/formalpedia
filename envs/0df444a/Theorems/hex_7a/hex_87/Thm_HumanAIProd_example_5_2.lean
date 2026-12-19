-- Prove2me | Theorems.hex_7a.hex_87.Thm_HumanAIProd_example_5_2
-- name    : HumanAIProd.example_5_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T20:56:06.305666+00:00
-- url     : https://prove2.me/theorems/7a87ca18-fd4a-5bb5-b8c0-8a2066da437f
-- title:
--   Example 5.2 — AI-literacy extremes: effort–skill reversal and a multimodal steady state (corrected: tie ≥ γ)
-- statement:
--   Let $p(x)=\min(1,x)$, $c(e)=\gamma e$ with $0<\gamma<1$, $h(s,a)=s+a$, $\bar a=1$, $0<q<1$, and skills $0<s_L<s_H<1$ with $v(s_L)=1/2$ and $v(s_H)=1$ (no other condition on $v$). Then:
--   - for every $s\in(0,1)$ and posterior reliability $q'\in[0,1]$, $e^\star(s,1,q')>0$ iff $P(a=0\mid\hat a,s)=1-q'\ge\gamma$;
--   - $q_{\bar a}(s_L)=q_0(s_L)=q$ (for the low type the posterior equals the prior, so $P(a=0\mid\hat a,s_L)=1-q$), and $q_{\bar a}(s_H)=1$, $q_0(s_H)=0$ (so $P(a=0\mid\hat a,s_H)=\mathbb 1(\hat a=0)$);
--   - if $1-q<\gamma<1$: $e^\star_v(s_L,1,q)=0$ and $e^\star_v(s_H,1,q)=(1-q)(1-s_H)>0$;
--   - if moreover $s_M\in(s_L,s_H)$ has $v(s_M)=1$, then for every transition function $\lambda>0$ (increasing) and every $\mu$ with $\lambda(0)<\mu<\lambda((1-q)(1-s_M))$, the steady state on $(s_L,s_M,s_H)$ is multimodal.
--
--   The paper states the effort condition with $>\gamma$. Under the largest-maximizer rule a tie gives positive effort, so the first bullet uses $\ge\gamma$; see the differences below.
--
--   Differences from the source:
--   - encoding: π is the steady state of the birth–death chain, given by Equation (2) through Lemma A.1 ([GS01]) → π defined by the closed form (2); reason: Lemma A.1 is quoted from [GS01] and excluded from the mission; (2) is the paper's own formula
--   - reading: λ(·) > 0 increasing (Section 5) → λ e > 0 for e ≥ 0 and StrictMonoOn λ [0, ∞); reason: Section 5 standing assumption, p. 17
--   - reading: v(s_L) = 1/2 and v(s_H) = 1 (and v(s_M) = 1) with the Section 5 v hypotheses → v is constrained only at the listed skills; reason: with s_L > 0, v(s_L) = 1/2 = v(0) is incompatible with a strictly increasing v; the example only uses these values
--   - encoding: 'exerts positive effort iff …' for a signal follower with skill s → for every s ∈ (0, 1) and every posterior q' ∈ [0, 1]: e⋆(s, 1, q') > 0 ↔ γ ≤ 1 − q'; reason: the posteriors P(a = ā | â, s) range over [0, 1]
--   - correction: positive effort iff P(a = 0 | â, s) > γ → positive effort iff P(a = 0 | â, s) ≥ γ; reason: with the largest maximizer (footnote 1), at P(a = 0 | â, s) = γ the utility is flat between 0 and 1 − s and the effort is 1 − s > 0 (Lemma 4.5, case q ≤ (β − γ)/β with β = 1); the paper's '>' comes from the marginal-benefit test that ignores the tie
-- source:
--   Ali Aouad, Thodoris Lykouris and Huiying Zhong, Human-AI Productivity Paradoxes: Modeling the Interplay of Skill, Effort, and AI Assistance, arXiv:2605.11350v2, Example 5.2, p. 17

import Definitions.hex_f4.hex_d7.Def_HumanAIProd_Literacy

namespace HumanAIProd

open Set

/-- Example 5.2 (arXiv:2605.11350v2, pp. 17–18), corrected at the tie. Let `p(x) = min(1, x)`,
`c(e) = γe` with `0 < γ < 1`, `ā = 1`, `0 < q < 1`, and skills `0 < s_L < s_H < 1` with
`v(s_L) = 1/2` and `v(s_H) = 1` (no other condition on `v`).
* A signal follower with skill `s ∈ (0, 1)` and posterior reliability `q' ∈ [0, 1]` exerts
  positive effort iff `P(a = 0 | â, s) = 1 − q' ≥ γ` (the paper writes `> γ`; under the
  largest-maximizer rule, footnote 1, the tie gives positive effort).
* At `s_L` both posteriors equal the prior `q`; at `s_H` they are `1` (after `â = ā`) and `0`.
* If `1 − q < γ < 1`: `e⋆_v(s_L, ā, q) = 0` and `e⋆_v(s_H, ā, q) = (1 − q)(1 − s_H) > 0`.
* If moreover `s_M ∈ (s_L, s_H)` has `v(s_M) = 1`, then for any `λ > 0` and
  `λ(0) < μ < λ((1 − q)(1 − s_M))` the steady state on `(s_L, s_M, s_H)` is multimodal. -/
theorem example_5_2 (γ q sL sH : ℝ) (v : ℝ → ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hq0 : 0 < q)
    (hq1 : q < 1) (hsL : 0 < sL) (hLH : sL < sH) (hsH : sH < 1) (hvL : v sL = 1 / 2)
    (hvH : v sH = 1) :
    (∀ s q', 0 < s → s < 1 → 0 ≤ q' → q' ≤ 1 →
        (0 < effort (fun x => min 1 x) (fun s a => s + a) γ s 1 q' ↔ γ ≤ 1 - q')) ∧
      (postA v q sL = q ∧ post0 v q sL = q) ∧
      (postA v q sH = 1 ∧ post0 v q sH = 0) ∧
      (1 - q < γ →
        effortV (fun x => min 1 x) γ v sL 1 q = 0 ∧
          effortV (fun x => min 1 x) γ v sH 1 q = (1 - q) * (1 - sH) ∧
          0 < (1 - q) * (1 - sH)) ∧
      (∀ (sM μ : ℝ) (lam : ℝ → ℝ), 1 - q < γ → sL < sM → sM < sH → v sM = 1 →
        (∀ e, 0 ≤ e → 0 < lam e) → StrictMonoOn lam (Ici 0) →
        lam 0 < μ → μ < lam ((1 - q) * (1 - sM)) →
        IsMultimodal 3 (piV (fun x => min 1 x) γ v lam μ 1 q 3
          (fun k => if k = 1 then sL else if k = 2 then sM else sH))) := by sorry

end HumanAIProd
