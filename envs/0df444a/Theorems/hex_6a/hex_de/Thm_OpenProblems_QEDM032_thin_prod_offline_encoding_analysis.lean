-- Prove2me | Theorems.hex_6a.hex_de.Thm_OpenProblems_QEDM032_thin_prod_offline_encoding_analysis
-- name    : OpenProblems.QEDM032.thin_prod_offline_encoding_analysis
-- status  : Proved
-- author  : @nirsi_math
-- created : 2026-12-02T22:22:13.898926+00:00
-- url     : https://prove2.me/theorems/6ade06bd-b7ed-517c-a312-5a0ba9a0b0d8
-- title:
--   QED-M032: the encoding and tiling cost of the offline thin-product algorithm
-- statement:
--   **The encoding and tiling cost of the offline thin-product algorithm.**
--
--   Under the hypotheses of `thin_prod_offline_construction`, there is a constant $C\ge 0$ such that for every thin-product instance with $|W|$ requested pairs,
--   $$
--   \frac{m\,25^L\,N}{K_g\,N_0}
--   + N L^4 + \frac{L N^2}{N_0^2} + L^2 |W|
--   \;\le\; C\left(\frac{N^2}{D^\gamma}+1\right),
--   $$
--   with the same notation as in the sibling child `thin_prod_offline_leaf_analysis`.
--
--   This is the numerical part of the analysis in Tomar, Section 5, paragraph "Encodings and tiles". The band encodings cost $O(m25^LN/(K_gN_0))$, and the paper's condition
--   $$
--   \frac{mD^\gamma 25^L}{K_gN_0}\le N
--   $$
--   holds once $m$ exceeds a constant depending on $\varepsilon$: it follows from $A(c)+\gamma\ln 2<(\ln 2)/\varepsilon$ and $N\ge 4^{(m-1)/\varepsilon}$ together with the bound $25^L\le (25/4)^{L}4^L$ and the estimate for $K$. For smaller $m$, $D$ is bounded and the inequality is trivial. The re-indexing maps, the lists of good sets, the tiling and the output locations cost $O(NL^{O(1)}+LN^2/N_0^2+L^2|W|)$; here $N_0=4^{L-m}\ge 4^{(c-1)m}=D_{\mathrm{pad}}^{c-1}$, and the hypotheses $b_c(y)<0$ with $0<y<1$ force $c>2$, while $\gamma<g/(2\ln 2)<1/4$, so $LN^2/N_0^2$ is dominated by $N^2/D^\gamma$. The term $L^2|W|$ is at most $L^2N^2/\sqrt D$, which is also dominated.
--
--   **Formalization Note.** The three terms are `encodingOps` and `setupOps` from `Definitions.Def_QED_M032_OfflineConstruction`; the remaining factor $L^2$ of the leaf cost is handled in `thin_prod_offline_leaf_analysis`.
-- source:
--   Tomar, Which Fine-Grained Lower Bounds Survive the Refutation of 3SUM and APSP?, Version 4, 27 October 2026, hexagon:2611.00388v1, Section 5, proof of Theorem 5.1, pp. 14-16; building on Majdoddin, arXiv:2610.17420, Sections 3-6 and Lemma 6.1, and Alman-Vassilevska Williams, arXiv:2610.06783, Section 2.4.2 and Lemma 10.

import Mathlib
import Definitions.hex_b3.hex_43.Def_QED_M032
import Definitions.hex_43.hex_df.Def_QED_M032_Offline
import Definitions.hex_a4.hex_9f.Def_QED_M032_OfflineConstruction

namespace OpenProblems.QEDM032
theorem thin_prod_offline_encoding_analysis (ε c y γ : ℝ) (hε : 0 < ε) (hc : 1 < c)
    (hy0 : 0 < y) (hy1 : y < 1) (hf : f y < 0) (hb : b c y < 0) (hγ : 0 < γ)
    (hγg : γ < -(max (f y) (b c y)) / (2 * Real.log 2))
    (hγε : A c + γ * Real.log 2 < Real.log 2 / ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (K : ℕ) (x : ThinInst ε K),
      encodingOps c x.N x.D + setupOps c x.N x.D x.pairs.length ≤
        C * ((x.N : ℝ) ^ 2 / (x.D : ℝ) ^ γ + 1) := by sorry
end OpenProblems.QEDM032
