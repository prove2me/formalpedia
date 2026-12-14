-- Prove2me | Theorems.hex_93.hex_3d.Thm_CoherentZThreshold_proposition_2
-- name    : CoherentZThreshold.proposition_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:24:47.489103+00:00
-- url     : https://prove2.me/theorems/933de5da-4642-5f48-9268-9ebd99fde02d
-- title:
--   Proposition 2: $F_e(\Lambda^f)=\sum_sQ_{s,f(s)}$, and the ML recovery is optimal
-- statement:
--   Fix a CSS code and angles $\theta\in(-\pi/4,\pi/4)^n$. Then:
--   1. for every syndrome-dependent decision rule $f$ (with any admissible recovery vectors), $F_e(\Lambda^f)=\sum_{\mathbf s}Q_{\mathbf s,f(\mathbf s)}$ (76);
--   2. for every maximum-likelihood decoder $\hat{\mathbf u}$, $F_e^{\mathrm{ML}}=F_e(\Lambda^{\hat{\mathbf u}})=\sum_{\mathbf s}\max_{\mathbf u}Q_{\mathbf s,\mathbf u}$ (77);
--   3. $F_e(\Lambda^{\mathrm{ML}})\ge F_e(\Lambda^f)$ for every decision rule $f$ (78).
--
--   Differences from the source:
--   - encoding: a CSS code of Sec. II B with fixed logical matrices $O_X,O_Z$ → `CSSCode n mX mZ k`, bundling $H_X,H_Z,O_X,O_Z$ with full row rank, $H_ZH_X^\top=0$, (5) and (7)–(9); reason: the standing assumptions of Sec. II B as structure fields; the same codes
--   - encoding: the recovery $R^f_s=Z(\mathbf e)$ for some $\mathbf e$ with $\mathbf eH_X^\top=\mathbf s$, $\mathbf eO_X^\top=f(\mathbf s)$ (53)–(54) → every function `e` with `IsRecoveryFor C f e`; reason: the paper notes that the action does not depend on the choice of $\mathbf e$; the Lean statement holds for every admissible choice
--   - encoding: $F_e$ (29) of the logical channel $\Lambda^f$ on $\mathcal Q\cong(\mathbb C^2)^{\otimes k}$ with Kraus operators $K^f_s=R^f_s\Pi_sU_\theta\Pi_{\mathcal Q}$ (71) → `entFidelity (logicalChannel C θ e)`: the real part of (29) for the channel with Kraus operators $V^\dagger K_sV$, $V|\alpha\rangle=|\bar\alpha\rangle_Z$; reason: $K_s$ maps $\mathcal Q$ into $\mathcal Q$, so these are the Kraus operators (71) written in the logical Z basis; (29) is a real number
--   - encoding: $\max_{\mathbf u}$ / $\max_{\alpha,\mu}$ over a finite set → `⨆` over the finite nonempty type; reason: the real supremum of a finite nonempty family is its maximum
-- source:
--   Tamiya, Koashi, Proof of a positive coherent-error threshold for topological quantum codes, arXiv:2609.20708v1, Proposition 2, p. 8

import Mathlib
import Definitions.hex_49.hex_85.Def_CoherentZThreshold_Polymer

open Matrix Filter Topology

namespace CoherentZThreshold

/-- **Proposition 2** (p. 8). For every syndrome-dependent decision rule `f` (with any admissible
recovery vectors `e`), `F_e(Λ^f) = Σ_s Q_{s,f(s)}` (76). For every maximum-likelihood decoder `û`,
`F_e^ML = Σ_s max_u Q_{s,u}` (77), and `F_e(Λ^ML) ≥ F_e(Λ^f)` for every `f` (78). -/
theorem proposition_2 {n mX mZ k : ℕ} (C : CSSCode n mX mZ k) (θ : Fin n → ℝ) (hθ : ∀ j, |θ j| < Real.pi / 4) :
    (∀ (f : F2Vec mX → F2Vec k) (e : F2Vec mX → F2Vec n), IsRecoveryFor C f e →
      entFidelity (logicalChannel C θ e) = ∑ s : F2Vec mX, Qprob C θ s (f s)) ∧
    (∀ (uhat : F2Vec mX → F2Vec k) (e : F2Vec mX → F2Vec n), IsMLDecoder C θ uhat →
      IsRecoveryFor C uhat e →
      entFidelity (logicalChannel C θ e) = ∑ s : F2Vec mX, ⨆ u : F2Vec k, Qprob C θ s u) ∧
    (∀ (uhat f : F2Vec mX → F2Vec k) (e e' : F2Vec mX → F2Vec n), IsMLDecoder C θ uhat →
      IsRecoveryFor C uhat e → IsRecoveryFor C f e' →
      entFidelity (logicalChannel C θ e') ≤ entFidelity (logicalChannel C θ e)) := by sorry

end CoherentZThreshold
