-- Prove2me | Theorems.hex_60.hex_19.Thm_EnumeratingComplexity224_Dichotomy_stage_step
-- name    : EnumeratingComplexity224.Dichotomy.stage_step
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:56:46.976079+00:00
-- url     : https://prove2.me/theorems/601958a6-10f8-5c04-ae8c-2165ad106592
-- title:
--   One stage of the slow process, seen from a single tape
-- statement:
--   Let $s_t=(N^t(w),\sigma_t(w),\text{released},\text{collected})$ be the state of the slow ant $w$ after stage $t$ of the process $N$ with parameters $k,l$. Initially $s_0=(\emptyset,\text{free},\text{no},\text{no})$.
--
--   For each stage $t+1$, let $s_0'$ be the state after scattering:
--
--   $$s_0'=\begin{cases}(P^{*\,t+1}(w),\ \text{free},\ \text{released},\ \text{not collected}) & \text{if } s_t \text{ is frozen and some cat sits at } N^t(w),\\ (N^t(w),\ \sigma_t(w),\ \text{not released},\ \text{not collected}) & \text{otherwise.}\end{cases}$$
--
--   Then either $s_{t+1}=s_0'$, or the collecting loop moved the ant at this stage. In the second case $s_{t+1}$ is frozen and marked collected, it keeps the release flag of $s_0'$, $s_0'$ was free, and
--
--   $$N(s_0')\subseteq N^{t+1}(w)\subseteq P^{*\,t+1}(w).$$
--
--   This is the local, per-tape description of the two operations. Lemmas 14, 16, 17 and 18 rely on it.
--
--   **Formalization Note** Cats are the outputs within $t+1$ steps of the deterministic machine on all programs of length at most $l$ (`catPositions`), and $P^{*\,t+1}(w)$ is the fast position computed from the length-$(t+1)$ prefix of $w$.
-- source:
--   Shekhovtsov, Vereshchagin, Zakharov, Enumerating Complexity Revisited, STOC 2027 submission #224, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/224.pdf, §3.1 pp.7–8 (Scattering, Collecting) and the state-alternation remark on p.9

import Definitions.hex_fc.hex_8a.Def_EnumeratingComplexity224_Dichotomy_Process

namespace EnumeratingComplexity224.Dichotomy

theorem stage_step (m p : Machine) (k l : ℕ) (w : Tape) :
    slowState m p k l 0 w = ((∅ : Finset ℕ), false, false, false) ∧
    ∀ t : ℕ,
      let s := slowState m p k l t w
      let s' := slowState m p k l (t + 1) w
      let s0 : SlowState :=
        if (frozen s && (catPositions m l (t + 1)).contains (position s)) = true then
          (fastPosition p (t + 1) (tapePrefix w (t + 1)), false, true, false)
        else (position s, frozen s, false, false)
      s' = s0 ∨
        (collected s' = true ∧ frozen s' = true ∧ released s' = released s0 ∧
          frozen s0 = false ∧ position s0 ⊆ position s' ∧
          position s' ⊆ fastPosition p (t + 1) (tapePrefix w (t + 1))) := by sorry

end EnumeratingComplexity224.Dichotomy
