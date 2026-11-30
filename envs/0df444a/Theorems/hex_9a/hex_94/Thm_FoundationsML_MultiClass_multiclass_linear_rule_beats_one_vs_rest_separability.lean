-- Prove2me | Theorems.hex_9a.hex_94.Thm_FoundationsML_MultiClass_multiclass_linear_rule_beats_one_vs_rest_separability
-- name    : FoundationsML.MultiClass.multiclass_linear_rule_beats_one_vs_rest_separability
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T07:14:04.952964+00:00
-- url     : https://prove2.me/theorems/9a94f413-9b6c-51d0-ae8f-b86edb4772d5
-- title:
--   Argmax-linear rules separate data that one-vs-rest cannot: $(-1,0,1)$ labelled $(0,1,2)$ (Weston–Watkins, Section 3)
-- statement:
--   This formalizes the second remark after the multi-class SVM of Weston and Watkins (*Support vector machines for multi-class pattern recognition*, ESANN 1999, Section 3, p. 220). A decision function of the form (4),
--   $$
--   f(x)=\arg\max_{n}\big(\langle w_n,x\rangle+b_n\big),
--   $$
--   can be more powerful than a set of one-versus-rest binary classifiers. There are multi-class datasets that (4) separates perfectly, but on which some one-versus-rest binary problem has no error-free linear separator.
--
--   **Statement.** There are three points $x_1,x_2,x_3\in\mathbb R$ with three distinct labels $y_i\in\{0,1,2\}$ such that:
--
--   1. some $w,b\in\mathbb R^3$ satisfy $w_mx_i+b_m<w_{y_i}x_i+b_{y_i}$ for every $i$ and every $m\neq y_i$, so the rule (4) classifies all points correctly with strict margins;
--   2. there is no affine function $x\mapsto ax+c$ that is strictly positive on the points of class $1$ and strictly negative on the other points. So the one-versus-rest classifier for class $1$ cannot be trained without error.
--
--   The example is $x=(-1,0,1)$ with labels $(0,1,2)$: the middle class is enclosed by the other two. The paper's own example places classes inside segments of a sphere, which is the same phenomenon in higher dimension.
-- source:
--   Weston and Watkins, Support Vector Machines for Multi-Class Pattern Recognition, ESANN 1999, pp. 219-224, https://www.esann.org/sites/default/files/proceedings/legacy/es1999-461.pdf, Section 3, remark after Eq. (4) ('a decision function of the form (4) can be more powerful than a set of one-versus-rest binary classifiers', p. 220)

import Mathlib

namespace FoundationsML.MultiClass

theorem multiclass_linear_rule_beats_one_vs_rest_separability :
    ∃ (x : Fin 3 → ℝ) (y : Fin 3 → Fin 3),
      -- separable by a multi-class linear decision rule (4)
      (∃ (w b : Fin 3 → ℝ), ∀ i m, m ≠ y i → w m * x i + b m < w (y i) * x i + b (y i)) ∧
      -- but the one-versus-rest problem for class 1 is not linearly separable
      ¬ ∃ (a c : ℝ), ∀ i, (y i = 1 → 0 < a * x i + c) ∧ (y i ≠ 1 → a * x i + c < 0) := by sorry

end FoundationsML.MultiClass
