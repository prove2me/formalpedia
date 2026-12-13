-- Prove2me | Theorems.hex_bc.hex_a2.Thm_CoherentZThreshold_lemma_3
-- name    : CoherentZThreshold.lemma_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:23:45.594941+00:00
-- url     : https://prove2.me/theorems/bca2c370-1884-5698-a1ff-0881ed6aaf1d
-- title:
--   Lemma 3: $1-F_e^{\mathrm{ML}}\le\frac12\sum_{u\ne v}B_{u,v}$
-- statement:
--   Fix a CSS code and angles $\theta\in(-\pi/4,\pi/4)^n$. For every maximum-likelihood decoder (with any admissible recovery),
--   $$1-F_e^{\mathrm{ML}}\le\frac12\sum_{\mathbf u\ne\mathbf v}B_{\mathbf u,\mathbf v},\qquad B_{\mathbf u,\mathbf v}=\sum_{\mathbf s}|A_{\mathbf s,\mathbf u}A_{\mathbf s,\mathbf v}|,$$
--   the sum running over ordered pairs of distinct logical classes.
--
--   Differences from the source:
--   - encoding: a CSS code of Sec. II B with fixed logical matrices $O_X,O_Z$ → `CSSCode n mX mZ k`, bundling $H_X,H_Z,O_X,O_Z$ with full row rank, $H_ZH_X^\top=0$, (5) and (7)–(9); reason: the standing assumptions of Sec. II B as structure fields; the same codes
--   - encoding: the recovery $R^f_s=Z(\mathbf e)$ for some $\mathbf e$ with $\mathbf eH_X^\top=\mathbf s$, $\mathbf eO_X^\top=f(\mathbf s)$ (53)–(54) → every function `e` with `IsRecoveryFor C f e`; reason: the paper notes that the action does not depend on the choice of $\mathbf e$; the Lean statement holds for every admissible choice
--   - encoding: $F_e$ (29) of the logical channel $\Lambda^f$ on $\mathcal Q\cong(\mathbb C^2)^{\otimes k}$ with Kraus operators $K^f_s=R^f_s\Pi_sU_\theta\Pi_{\mathcal Q}$ (71) → `entFidelity (logicalChannel C θ e)`: the real part of (29) for the channel with Kraus operators $V^\dagger K_sV$, $V|\alpha\rangle=|\bar\alpha\rangle_Z$; reason: $K_s$ maps $\mathcal Q$ into $\mathcal Q$, so these are the Kraus operators (71) written in the logical Z basis; (29) is a real number
-- source:
--   Tamiya, Koashi, Proof of a positive coherent-error threshold for topological quantum codes, arXiv:2609.20708v1, Lemma 3, p. 9

import Mathlib
import Definitions.hex_49.hex_85.Def_CoherentZThreshold_Polymer

open Matrix Filter Topology

namespace CoherentZThreshold

/-- **Lemma 3** (Eq. (81), p. 9). For every maximum-likelihood decoder `û` (with any admissible
recovery), `1 − F_e^ML ≤ ½ Σ_{u ≠ v} B_{u,v}`. -/
theorem lemma_3 {n mX mZ k : ℕ} (C : CSSCode n mX mZ k) (θ : Fin n → ℝ) (hθ : ∀ j, |θ j| < Real.pi / 4)
    (uhat : F2Vec mX → F2Vec k) (e : F2Vec mX → F2Vec n) (hML : IsMLDecoder C θ uhat)
    (he : IsRecoveryFor C uhat e) :
    1 - entFidelity (logicalChannel C θ e) ≤
      1 / 2 * ∑ p ∈ Finset.univ.filter (fun p : F2Vec k × F2Vec k => p.1 ≠ p.2), pairOverlap C θ p.1 p.2 := by sorry

end CoherentZThreshold
