-- Prove2me | Theorems.hex_53.hex_d6.Thm_FoundationsML_MultiClass_multiclass_svm_structured_reformulation
-- name    : FoundationsML.MultiClass.multiclass_svm_structured_reformulation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T07:34:50.911816+00:00
-- url     : https://prove2.me/theorems/53d63d24-cc16-4243-9082-0728953e729a
-- title:
--   Multi-class SVM rewritten as the structured-prediction problem (9.21)
-- statement:
--   Let $\mathcal X$ be an input space, $\mathcal Y$ a finite label set with at least two elements, $E$ a real inner-product (feature) space and $\Phi:\mathcal X\to E$ a feature map. Let $(x_1,y_1),\dots,(x_m,y_m)$ be a labeled sample and $C\in\mathbb R$. A multi-class linear predictor is a family $W=(w_l)_{l\in\mathcal Y}$ of weight vectors $w_l\in E$, viewed as one vector of the Hilbert direct sum $E^{\mathcal Y}$ with $\|W\|^2=\sum_{l}\|w_l\|^2$. Define the joint feature map $\Psi:\mathcal X\times\mathcal Y\to E^{\mathcal Y}$ by placing $\Phi(x)$ in coordinate $y$ and $0$ elsewhere.
--
--   Then:
--
--   1. For all $x\in\mathcal X$ and $y\in\mathcal Y$, $\langle W,\Psi(x,y)\rangle=\langle w_y,\Phi(x)\rangle$.
--   2. The structured objective (9.21) equals the multi-class SVM objective in hinge form:
--   $$
--   \frac12\|W\|^2+C\sum_{i=1}^m\max_{y\neq y_i}\max\bigl(0,\,1-\langle W,\Psi(x_i,y_i)-\Psi(x_i,y)\rangle\bigr)
--   =\frac12\sum_{l\in\mathcal Y}\|w_l\|^2+C\sum_{i=1}^m\max\Bigl(0,\,1-\bigl(\langle w_{y_i},\Phi(x_i)\rangle-\max_{l\neq y_i}\langle w_l,\Phi(x_i)\rangle\bigr)\Bigr).
--   $$
--
--   This is the claim on p. 234 that the optimization problem of multi-class SVMs "can be rewritten equivalently" as (9.21), with the linear hypothesis $x\mapsto\arg\max_y\langle W,\Psi(x,y)\rangle$. Together with the slack/hinge identity for the multi-class SVM, it identifies the two programs exactly, so that M3N (9.22) and SVMStruct are genuine loss-sensitive generalizations of multi-class SVMs.
--
--   **Formalization Note** The direct sum is Mathlib's `PiLp 2 (fun _ : Y => E)`, and $\Psi(x,y)$ is `WithLp.toLp 2 (Pi.single y (Φ x))`. The maxima over $y\neq y_i$ are `Finset.sup'` over `Finset.univ.erase (y i)`, nonempty because `Y` is nontrivial.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning (2nd ed., 2018), Section 9.5, p. 234, problem (9.21); multi-class SVM primal of Section 9.3.1 (p. 221)

import Mathlib

namespace FoundationsML.MultiClass

theorem multiclass_svm_structured_reformulation {X E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype Y] [DecidableEq Y] [Nontrivial Y] {m : ℕ}
    (Φ : X → E) (x : Fin m → X) (y : Fin m → Y) (C : ℝ) (W : PiLp 2 (fun _ : Y => E)) :
    (∀ (x' : X) (y' : Y),
      inner ℝ W (WithLp.toLp 2 (Pi.single y' (Φ x')) : PiLp 2 (fun _ : Y => E)) =
        inner ℝ (W y') (Φ x')) ∧
    (1 / 2) * ‖W‖ ^ 2 + C * ∑ i, (Finset.univ.erase (y i)).sup'
        Finset.univ_nontrivial.erase_nonempty (fun y' => max 0 (1 - inner ℝ W
          ((WithLp.toLp 2 (Pi.single (y i) (Φ (x i))) : PiLp 2 (fun _ : Y => E)) -
            (WithLp.toLp 2 (Pi.single y' (Φ (x i))) : PiLp 2 (fun _ : Y => E))))) =
      (1 / 2) * ∑ l, ‖W l‖ ^ 2 + C * ∑ i, max 0 (1 - (inner ℝ (W (y i)) (Φ (x i)) -
        (Finset.univ.erase (y i)).sup' Finset.univ_nontrivial.erase_nonempty
          (fun l => inner ℝ (W l) (Φ (x i))))) := by sorry

end FoundationsML.MultiClass
