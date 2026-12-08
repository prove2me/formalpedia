-- Prove2me | Theorems.hex_bd.hex_a2.Thm_ZeroCapacityChannels_nh4_nonconvexity_criteria
-- name    : ZeroCapacityChannels.nh4_nonconvexity_criteria
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:46:28.876253+00:00
-- url     : https://prove2.me/theorems/bda24505-917e-5026-bb3d-e371b39de06f
-- title:
--   Printed four-dimensional nonconvexity example (corrected: refuted as printed: $N_H^{(4)}$ not PPT, $I_c(N_H^{(4)}\otimes A_e^{(4)},\rho^{AC})<0$) — $\rho^{AC}$ swap-symmetric
-- statement:
--   Consider the printed channel $N_H^{(4)}$ of SOM p. 4, the 50% erasure channel $A_e^{(4)}$ on $C=C_1C_2$, and the displayed state
--   $$\rho^{AC}=\tfrac12\big(|0\rangle\langle0|^{A_1}\otimes|0\rangle\langle0|^{C_1}+|1\rangle\langle1|^{A_1}\otimes|1\rangle\langle1|^{C_1}\big)\otimes|\phi^+\rangle\langle\phi^+|^{A_2C_2}.$$
--   Then $N_H^{(4)}$ is not PPT (so it is not a private Horodecki channel); $\rho^{AC}$ is a state, symmetric under interchanging $A=A_1A_2$ and $C=C_1C_2$; and $I_c(N_H^{(4)}\otimes A_e^{(4)},\rho^{AC})<0$.
--
--   **Source note** The page claims that this example satisfies the nonconvexity criteria: $N_H$ a private Horodecki channel and $I_c(N_H\otimes A_e,\rho^{AC})>0$ for a swap-symmetric $\rho^{AC}$. For the printed Kraus list both criteria about the channel fail (DISPROOF.md), and this item states the refutation. The partial-transposed Choi matrix has the negative $2\times2$ principal minor $-q^2/4$, and $I_c(N_H^{(4)}\otimes A_e^{(4)},\rho^{AC})\approx-0.072$. The criteria about the state hold.
--
--   Differences from the source:
--   - correction: N_H^(4) is a private Horodecki channel and Ic(N_H^(4) ⊗ A_e^(4), ρ^{AC}) > 0 → ¬ IsPPTChannel NH4 and Ic(NH4 ⊗ A_e^(4), rhoAC4) < 0; reason: refuted as printed: the partial-transposed Choi matrix has a 2×2 principal minor [[0, q/2], [q/2, 0]] with determinant −q²/4 < 0, and the coherent information at the displayed state is ≈ −0.072 (DISPROOF.md)
--   - reading: 'satisfy these criteria with respect to the state ρ^{AC}' → the criteria of the preceding paragraph as separate clauses: the channel criteria (refuted, previous line) and IsDensity rhoAC4, IsSwapSymmetric rhoAC4; reason: the criteria are listed in the sentence before ('Fix a private Horodecki channel … satisfying Ic(N_H ⊗ A_e, ρ^{AC}) > 0'); the same-dimension criterion is the shared input type
--   - encoding: A = A1A2, C = C1C2, A ≃ C → both indexed by Fin 2 × Fin 2; reason: the paper's identification
--   - encoding: a quantum channel N with input A, output B and environment E → WildeQIT.QChannel Kraus family (finite index ι, Σ K†K = I); E is the Kraus index of the Kraus-built Stinespring isometry Σ_k K_k ⊗ |k⟩; reason: every finite-dimensional channel has a Kraus form, and all Stinespring environments give the same entropies; same instances
--   - encoding: a 50% erasure channel A_e with input C of dimension d → halfErasure C: Kraus operators (1/√2)Σ_x|x⟩⟨x| into C and (1/√2)|e⟩⟨j|, output Option C (none = erasure flag |e⟩); reason: the standard 50% erasure channel ρ ↦ ½ρ ⊕ ½Tr(ρ)|e⟩⟨e|; Ic does not depend on the Kraus representation
-- source:
--   Smith, Yard, Quantum Communication With Zero-Capacity Channels, arXiv:0807.4935v2, Four-dimensional example meets the nonconvexity criteria (SOM p. 5)

import Mathlib
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel
import Definitions.hex_06.hex_80.Def_ZeroCapacityChannels_Basics
import Definitions.hex_23.hex_a8.Def_ZeroCapacityChannels_coherentInfo
import Definitions.hex_2f.hex_e5.Def_ZeroCapacityChannels_privateInfo
import Definitions.hex_b9.hex_bd.Def_ZeroCapacityChannels_IsSymmetricChannel
import Definitions.hex_19.hex_25.Def_ZeroCapacityChannels_QA
import Definitions.hex_2d.hex_fa.Def_ZeroCapacityChannels_halfErasure
import Definitions.hex_5a.hex_c4.Def_ZeroCapacityChannels_IsPPTChannel
import Definitions.hex_2d.hex_fc.Def_ZeroCapacityChannels_IsPrivateHorodecki
import Definitions.hex_4d.hex_88.Def_ZeroCapacityChannels_NH4
import Definitions.hex_81.hex_3a.Def_ZeroCapacityChannels_flaggedMixture

/-!
Smith, Yard, arXiv:0807.4935v2, SOM p. 5 (PDF 19): "In particular, the channel `N_H^(4)` from the
previous section and a four-dimensional erasure channel `A_e^(4)` satisfy these criteria with
respect to the state
`ρ^{AC} = ½ (|0⟩⟨0|^{A1} ⊗ |0⟩⟨0|^{C1} + |1⟩⟨1|^{A1} ⊗ |1⟩⟨1|^{C1}) ⊗ |φ+⟩⟨φ+|^{A2C2}` where
`|φ+⟩ = (|00⟩ + |11⟩)/√2`, `A = A1A2` and `C = C1C2`." The criteria: `N_H` a private Horodecki
channel, `A_e` a 50% erasure channel with input of the same dimension, `ρ^{AC}` symmetric under
interchanging `A` and `C` with `Ic(N_H ⊗ A_e, ρ^{AC}) > 0`.
-/

namespace ZeroCapacityChannels

/-- **The four-dimensional example meets the nonconvexity criteria (SOM p. 5) — refuted as
printed.** The page claims that the printed `N_H^(4)` (a private Horodecki channel), the 50% erasure
channel `A_e^(4)` on `C = C1C2` and the displayed `ρ^{AC}` satisfy the criteria: `ρ^{AC}` symmetric
under interchanging `A = A1A2` and `C`, and `Ic(N_H^(4) ⊗ A_e^(4), ρ^{AC}) > 0`. The two criteria
about the channel fail: the printed `N_H^(4)` is not PPT (so not a private Horodecki channel), and
`Ic(N_H^(4) ⊗ A_e^(4), ρ^{AC}) < 0`. The criteria about the state hold: `ρ^{AC}` is a state and is
swap-symmetric. -/
theorem nh4_nonconvexity_criteria :
    ¬ IsPPTChannel NH4 ∧ IsDensity rhoAC4 ∧ IsSwapSymmetric rhoAC4 ∧
      coherentInfo (tensorChannel NH4 (halfErasure (Fin 2 × Fin 2))) rhoAC4 < 0 := by sorry

end ZeroCapacityChannels
