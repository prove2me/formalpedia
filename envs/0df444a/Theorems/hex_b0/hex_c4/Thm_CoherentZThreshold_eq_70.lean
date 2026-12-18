-- Prove2me | Theorems.hex_b0.hex_c4.Thm_CoherentZThreshold_eq_70
-- name    : CoherentZThreshold.eq_70
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:25:05.488748+00:00
-- url     : https://prove2.me/theorems/b0c4073c-45ad-51f0-b45d-9ad1a3eac153
-- title:
--   Eq. (70): $\frac12\|\Lambda^{\mathrm{ML}}_i-\mathrm{id}\|_\diamond\le2^{k_0}\sqrt{Cn_i}e^{-bd_i/2}$
-- statement:
--   Under the hypotheses of Theorem 1, for every $i$,
--   $$\frac12\big\|\Lambda^{\mathrm{ML}}_i-\mathrm{id}\big\|_\diamond\le2^{k_0}\sqrt{Cn_i}\,e^{-bd_i/2},\qquad C=(2^{k_0}-1)^2,\ b=\tfrac12\log(\delta_{\mathrm{th}}/\delta_*),$$
--   with the diamond norm (31) (reference system of the same dimension $2^{k_i}$); and the right-hand side tends to $0$ if $d_i/\log n_i\to\infty$.
--
--   Differences from the source:
--   - encoding: a CSS code of Sec. II B with fixed logical matrices $O_X,O_Z$ → `CSSCode n mX mZ k`, bundling $H_X,H_Z,O_X,O_Z$ with full row rank, $H_ZH_X^\top=0$, (5) and (7)–(9); reason: the standing assumptions of Sec. II B as structure fields; the same codes
--   - encoding: the recovery $R^f_s=Z(\mathbf e)$ for some $\mathbf e$ with $\mathbf eH_X^\top=\mathbf s$, $\mathbf eO_X^\top=f(\mathbf s)$ (53)–(54) → every function `e` with `IsRecoveryFor C f e`; reason: the paper notes that the action does not depend on the choice of $\mathbf e$; the Lean statement holds for every admissible choice
--   - encoding: $F_e$ (29) of the logical channel $\Lambda^f$ on $\mathcal Q\cong(\mathbb C^2)^{\otimes k}$ with Kraus operators $K^f_s=R^f_s\Pi_sU_\theta\Pi_{\mathcal Q}$ (71) → `entFidelity (logicalChannel C θ e)`: the real part of (29) for the channel with Kraus operators $V^\dagger K_sV$, $V|\alpha\rangle=|\bar\alpha\rangle_Z$; reason: $K_s$ maps $\mathcal Q$ into $\mathcal Q$, so these are the Kraus operators (71) written in the logical Z basis; (29) is a real number
--   - encoding: a family $\{\mathcal Q_i\}_{i\ge1}$ → a family indexed by $i\in\mathbb N$ (from $0$); reason: index shift; same families and limits
--   - encoding: a constant $k_0$ with $1\le k_i\le k_0$ (60) → `k0 : ℕ`; reason: the $k_i$ are integers: for a real $k_0$ the statement with $\lfloor k_0\rfloor$ gives a smaller constant $C$, so the two forms are equivalent
--   - encoding: the code distance $d=\min\{|L|:L\in\mathcal N(\mathcal S)\setminus(\mathcal S\cdot\mathcal Z)\}$ → `CSSCode.distance`: minimum of `pauliWt x z` over symplectic pairs $(x|z)$ with $H_Zx^\top=0$, $H_Xz^\top=0$, not both in the row spaces of $H_X$, $H_Z$; reason: Paulis up to phase are symplectic pairs; commuting with all generators is membership in $\mathcal N(\mathcal S)$; same minimum
--   - encoding: $\|\Phi\|_\diamond=\max_{\|X\|_1=1}\|(\mathrm{id}_R\otimes\Phi)(X)\|_1$ (31) → `diamondNorm`: the real supremum of the same set; reason: for the linear map $\Lambda-\mathrm{id}$ the set is nonempty and bounded and the supremum is attained
--   - encoding: constants $r$, $c$ bounding the row and column weights of $H_X$, $H_Z$ → `r c : ℕ`; reason: row and column weights are integers, so a real bound $r$ (resp. $c$) is the same condition as $\lfloor r\rfloor$ (resp. $\lfloor c\rfloor$); every constant built from $r$, $c$ ($\Delta_0$, $\delta_{\mathrm{th}}$, $t^r$) is monotone in the direction that makes the natural-number statement imply the real one
-- source:
--   Tamiya, Koashi, Proof of a positive coherent-error threshold for topological quantum codes, arXiv:2609.20708v1, Eq. (70), p. 8

import Mathlib
import Definitions.hex_49.hex_85.Def_CoherentZThreshold_Polymer

open Matrix Filter Topology

namespace CoherentZThreshold

/-- **Eq. (70)** (p. 8). Under the hypotheses of Theorem 1, for every `i`,
`½ ‖Λ^ML_i − id‖_⋄ ≤ 2^{k_0} √(C n_i) e^{−b d_i/2}` with `C = (2^{k_0} − 1)²`, `b = ½ log(δ_th/δ_*)`; and
the right-hand side tends to zero if `d_i / log n_i → ∞`. -/
theorem eq_70 (n mX mZ k : ℕ → ℕ) (C : ∀ i, CSSCode (n i) (mX i) (mZ i) (k i))
    (r c : ℕ) (hr : 2 ≤ r) (hc : 1 ≤ c) (hC : ∀ i, (C i).IsQLDPC r c)
    (hn : Tendsto n atTop atTop) (k0 : ℕ) (hk : ∀ i, 1 ≤ k i ∧ k i ≤ k0)
    (θ : ∀ i, Fin (n i) → ℝ) (hθ : ∀ i j, |θ i j| < Real.pi / 4)
    (δs : ℝ) (hδs : 0 < δs) (htan : ∀ i j, |Real.tan (2 * θ i j)| ≤ δs) (hδth : δs < deltaTh r c)
    (uhat : ∀ i, F2Vec (mX i) → F2Vec (k i)) (e : ∀ i, F2Vec (mX i) → F2Vec (n i))
    (hML : ∀ i, IsMLDecoder (C i) (θ i) (uhat i)) (he : ∀ i, IsRecoveryFor (C i) (uhat i) (e i)) :
    (∀ i, 1 / 2 * diamondNorm (fun ρ => logicalChannel (C i) (θ i) (e i) ρ - ρ) ≤
      (2 : ℝ) ^ k0 * Real.sqrt (((2 : ℝ) ^ k0 - 1) ^ 2 * (n i : ℝ)) *
        Real.exp (-(1 / 2 * Real.log (deltaTh r c / δs)) * ((C i).distance : ℝ) / 2)) ∧
    (Tendsto (fun i => ((C i).distance : ℝ) / Real.log (n i : ℝ)) atTop atTop →
      Tendsto (fun i => (2 : ℝ) ^ k0 * Real.sqrt (((2 : ℝ) ^ k0 - 1) ^ 2 * (n i : ℝ)) *
        Real.exp (-(1 / 2 * Real.log (deltaTh r c / δs)) * ((C i).distance : ℝ) / 2)) atTop (𝓝 0)) := by sorry

end CoherentZThreshold
