-- Prove2me | Theorems.hex_88.hex_70.Thm_FoundationsML_MultiClass_decision_tree_three_criteria_permissible
-- name    : FoundationsML.MultiClass.decision_tree_three_criteria_permissible
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T14:11:32.601618+00:00
-- url     : https://prove2.me/theorems/8870add3-e492-56e5-a452-cdaa8c767851
-- title:
--   Gini, entropy and $2\sqrt{q(1-q)}$ are permissible splitting criteria (Kearns–Mansour, Section 4)
-- statement:
--   This records the claim in Section 4 of Kearns and Mansour, *On the boosting ability of top-down decision tree learning algorithms* (STOC 1996; JCSS 1999), p. 5, that the three splitting criteria studied in the paper are permissible: "It is easily verified that both are permissible", together with the new criterion $2\sqrt{q(1-q)}$. The chapter notes of Chapter 9 of Mohri, Rostamizadeh and Talwalkar cite this paper.
--
--   **Setting.** A function $G$ on $[0,1]$ is permissible (Section 2 of the source) if it satisfies:
--
--   1. $G(x)=G(1-x)$ for all $x\in[0,1]$;
--   2. $G(1/2)=1$ and $G(0)=G(1)=0$;
--   3. $G$ is concave on $[0,1]$.
--
--   **Statement.** Each of the following three functions satisfies all three conditions:
--
--   1. the Gini criterion (used by CART), $G(q)=4q(1-q)$;
--   2. the binary entropy criterion (used by C4.5), normalized to base 2:
--   $$G(q)=H(q)=-q\log_2q-(1-q)\log_2(1-q);$$
--   3. the criterion $G(q)=2\sqrt{q(1-q)}$, for which the source obtains its best bounds.
--
--   Permissibility is the standing assumption under which the potential $G(T)$ dominates the training error. It is the property required of a splitting criterion in the top-down analysis of Theorems 8–10.
--
--   **Formalization Note.** The base-2 logarithm realizes the normalization $H(1/2)=1$. Lean's convention $0\cdot\log_20=0$ gives $H(0)=H(1)=0$. Each permissibility condition is stated explicitly for each function.
-- source:
--   Kearns, Mansour, On the boosting ability of top-down decision tree learning algorithms, STOC 1996 / JCSS 58 (1999); draft https://www.cis.upenn.edu/~mkearns/papers/topdown.pdf, p. 5, Section 4 ("It is easily verified that both are permissible") with the permissibility definition of Section 2, p. 2. Cited in Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., Section 9.6

import Mathlib

namespace FoundationsML.MultiClass

theorem decision_tree_three_criteria_permissible :
    ((∀ x ∈ Set.Icc (0:ℝ) 1, 4 * x * (1 - x) = 4 * (1 - x) * (1 - (1 - x))) ∧
      4 * (1 / 2 : ℝ) * (1 - 1 / 2) = 1 ∧ 4 * (0:ℝ) * (1 - 0) = 0 ∧ 4 * (1:ℝ) * (1 - 1) = 0 ∧
      ConcaveOn ℝ (Set.Icc 0 1) (fun q : ℝ => 4 * q * (1 - q))) ∧
    ((∀ x ∈ Set.Icc (0:ℝ) 1, -x * Real.logb 2 x - (1 - x) * Real.logb 2 (1 - x) =
        -(1 - x) * Real.logb 2 (1 - x) - (1 - (1 - x)) * Real.logb 2 (1 - (1 - x))) ∧
      -(1 / 2 : ℝ) * Real.logb 2 (1 / 2) - (1 - 1 / 2) * Real.logb 2 (1 - 1 / 2) = 1 ∧
      -(0:ℝ) * Real.logb 2 0 - (1 - 0) * Real.logb 2 (1 - 0) = 0 ∧
      -(1:ℝ) * Real.logb 2 1 - (1 - 1) * Real.logb 2 (1 - 1) = 0 ∧
      ConcaveOn ℝ (Set.Icc 0 1)
        (fun q : ℝ => -q * Real.logb 2 q - (1 - q) * Real.logb 2 (1 - q))) ∧
    ((∀ x ∈ Set.Icc (0:ℝ) 1, 2 * Real.sqrt (x * (1 - x)) =
        2 * Real.sqrt ((1 - x) * (1 - (1 - x)))) ∧
      2 * Real.sqrt ((1 / 2 : ℝ) * (1 - 1 / 2)) = 1 ∧ 2 * Real.sqrt ((0:ℝ) * (1 - 0)) = 0 ∧
      2 * Real.sqrt ((1:ℝ) * (1 - 1)) = 0 ∧
      ConcaveOn ℝ (Set.Icc 0 1) (fun q : ℝ => 2 * Real.sqrt (q * (1 - q)))) := by sorry

end FoundationsML.MultiClass
