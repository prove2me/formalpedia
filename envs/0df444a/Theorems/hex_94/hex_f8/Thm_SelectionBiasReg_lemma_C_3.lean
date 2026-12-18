-- Prove2me | Theorems.hex_94.hex_f8.Thm_SelectionBiasReg_lemma_C_3
-- name    : SelectionBiasReg.lemma_C_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:50:26.080985+00:00
-- url     : https://prove2.me/theorems/94f8ea76-874c-520a-a520-b5696c14b867
-- title:
--   Lemma C.3 — $(F,S_\eta,D,Q_{\ge0})$ violates Condition 3
-- statement:
--   In the construction of Theorem 5.1 ($\eta\in(0,1)$, $F$ a nonempty class of measurable regressors, $D$ a nonempty class of covariate laws), $(F,S_\eta,D,Q_{\ge0})$ violates Condition 3.
--
--   Differences from the source:
--   - generalization: every $D^\star\in D$ has a density and $\mathrm{supp}(D^\star)=\mathcal X$ → any nonempty class of probability measures; reason: not used by the proof; specializes to the paper's construction
--   - encoding: $S_\eta=\{s:\mathcal X\times\mathbb R\to[\eta,1]\}$ → the jointly measurable such $s$; reason: Definition 4 requires measurable selectors
--   - encoding: noise distributions with Lebesgue densities → tuples carry the density $q$ and the law $q\cdot\nu$; reason: the standing hypothesis of the paper's conditions; same instances
-- source:
--   Kher, Lee, Mehrotra and Zampetakis, Learning-Enabled Estimation: Tight Characterizations under Sample Selection Biases, arXiv:2609.38608v1, Lemma C.3, p. 56

import Mathlib
import Definitions.hex_f3.hex_2b.Def_SelectionBiasReg_Model
import Definitions.hex_a5.hex_49.Def_SelectionBiasReg_Identification
import Definitions.hex_20.hex_10.Def_SelectionBiasReg_Constructions

open MeasureTheory ProbabilityTheory

namespace SelectionBiasReg

/-- **Lemma C.3** (Kher, Lee, Mehrotra and Zampetakis, arXiv:2609.38608v1, Lemma C.3, p. 56).
In the construction of the proof of Theorem 5.1, `(F, S_η, D, Q_{≥0})` violates Condition 3.

**Formalization Note.** As in the proof of Theorem 5.1, `η ∈ (0, 1)`, `F` is a nonempty class of
measurable regressors and `D` a nonempty class of probability measures (the paper's additional
"has a density and `supp(D⋆) = X`" is not used and not required, a generalization). `S_η` is the
class of jointly measurable `[η, 1]`-valued selectors. -/
theorem lemma_C_3 {X : Type*} [MeasurableSpace X] (η : ℝ) (hη : 0 < η) (hη1 : η < 1)
    (F : Set (X → ℝ)) (hF : ∀ f ∈ F, Measurable f) (hFne : F.Nonempty) (D : Set (Measure X))
    (hD : ∀ μ ∈ D, IsProbabilityMeasure μ) (hDne : D.Nonempty) :
    ¬ Condition3 F (selectorsEta η) D noisesNonneg := by sorry

end SelectionBiasReg
