-- Prove2me | Theorems.hex_c1.hex_ba.Thm_CoherentQLDPC_lemma_6
-- name    : CoherentQLDPC.lemma_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:21:52.865206+00:00
-- url     : https://prove2.me/theorems/c1ba9fd5-4f22-5423-b16f-4d79b87678d6
-- title:
--   Lemma 6 — optimal recovery error bounded by the leakage $\|Q_U\circ(\mathrm{id}-D_A)\|_\diamond$
-- statement:
--   Let a stabilizer code with encoding isometry $V$ be given, let $U$ be a unitary on the physical system, $\mathcal N_U=\mathcal M\circ\mathrm{Ad}_U\circ\mathcal E$, and let $Q_U(X)=\sum_s\mathrm{Tr}(K_s^\dagger K_sX)|s\rangle\langle s|$ with $K_s=\Pi_sUV$ be the complementary channel.
--
--   **Lemma 6.**
--   $$\varepsilon^\star(\mathcal N_U)\le\sqrt{\big\|Q_U\circ(\mathrm{id}-D_A)\big\|_\diamond}.$$
--
--   The norm on the right measures how strongly the syndrome distribution depends on the logical input; the lemma turns its smallness into an approximate recovery guarantee.
--
--   **Formalization Note** Stated in squared form, $\varepsilon^\star(\mathcal N_U)^2\le\|Q_U\circ(\mathrm{id}-D_A)\|_\diamond$, in $[0,\infty]$.
--
--   Differences from the source:
--   - generalization: U the local coherent error → any unitary U on the physical system; reason: the proof uses only that W is a Stinespring isometry of N_U
--   - encoding: ε⋆ ≤ √‖Q_U ∘ (id − D_A)‖_⋄ → ε⋆² ≤ ‖Q_U ∘ (id − D_A)‖_⋄; reason: equivalent for nonnegative quantities
--   - encoding: logical errors and diamond norms as real numbers → values in [0, ∞] (ℝ≥0∞) and bounds through ENNReal.ofReal; reason: all quantities are finite and nonnegative; no instance changes
-- source:
--   Han, Zhao, Xu, Wang, Liu, Coherent error threshold for quantum LDPC codes, arXiv:2609.20537v1, Lemma 6, eq. (B14), p. 9

import Mathlib
import Definitions.hex_b0.hex_ab.Def_CoherentQLDPC_Channels

open Matrix
open scoped ENNReal

namespace CoherentQLDPC

/-- **Lemma 6**, arXiv:2609.20537v1, p. 9. For a stabilizer code with encoding isometry `V` and a
physical unitary `U`, the optimal recovery error of `N_U = M ∘ Ad_U ∘ E` satisfies
`ε⋆(N_U) ≤ √‖Q_U ∘ (id − D_A)‖_⋄` (B14), stated in squared form. -/
theorem lemma_6 {n : ℕ} (C : StabilizerCode n) (hC : C.IsValid)
    (U : QOp n) (hU : U ∈ Matrix.unitaryGroup (Qb n) ℂ) :
    C.optErr (C.channelU U) ^ 2 ≤ dnorm (C.complementary U ∘ (id - depol (Lq C.k))) := by sorry

end CoherentQLDPC
