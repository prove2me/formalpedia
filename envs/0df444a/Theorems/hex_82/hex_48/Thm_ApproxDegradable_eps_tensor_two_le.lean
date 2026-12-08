-- Prove2me | Theorems.hex_82.hex_48.Thm_ApproxDegradable_eps_tensor_two_le
-- name    : ApproxDegradable.eps_tensor_two_le
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:36:24.007042+00:00
-- url     : https://prove2.me/theorems/8248f934-a500-5505-80e6-e96d487ed16c
-- title:
--   Unnumbered claim, Section 5.A, p. 14: $\varepsilon_{\Phi\otimes\Phi}\le2\varepsilon_\Phi$
-- statement:
--   For every channel $\Phi:S(A)\to S(B)$ with Stinespring dilation $V$ (environment $E$), the degradability parameter (20) of two copies satisfies
--   $$\varepsilon_{\Phi\otimes\Phi}\le2\varepsilon_\Phi,$$
--   where $\Phi\otimes\Phi$ is dilated by $V\otimes V$ (complement $\Phi^c\otimes\Phi^c$) and $\varepsilon_{\Phi\otimes\Phi}$ is the infimum over channels $\Xi:S(B\otimes B)\to S(E\otimes E)$.
--
--   Differences from the source:
--   - encoding: a channel Φ : S(A) → S(B) with a Stinespring isometry V : A → B ⊗ E, complementary channel Φc(ρ) = tr_B VρV†, |E| = dim E → a Kraus family N : QChannel a b (environment E indexed by N.ι, |E| = card N.ι), Φc = complChannel N (Kraus operators (L_j)_{k,x} = (K_k)_{j,x}); reason: a Kraus family {K_k} is the same datum as the isometry V = Σ_k K_k ⊗ |k⟩_E, and every isometry V : A → B ⊗ E arises this way (K_k = (1 ⊗ ⟨k|)V)
--   - encoding: ‖Θ‖⋄ = max_{ρ ∈ D(A⊗A)} ‖(Θ ⊗ I_A)(ρ)‖tr (unhalved) → WildeQIT.diamondNorm, the supremum over all reference dimensions n and density operators on R_n ⊗ A of the trace norm (unhalved); reason: for a difference of channels a reference of dimension |A| attains the supremum, so the two values coincide; both are unhalved
--   - encoding: quantum systems are (nonzero) finite-dimensional Hilbert spaces → [Nonempty a] for the input index type; reason: excludes only the zero-dimensional input space, on which there is no state and the infimum is degenerate (junk value 0)
--   - encoding: ε_Φ = inf over cptp Ξ (20) → epsDeg, a real infimum over Kraus channels; reason: nonempty (replacement channels) and bounded below by 0 for a nonempty input, so the real infimum is the infimum
--   - reading: the complementary channel of Φ ⊗ Φ → the complement of the product dilation V ⊗ V, i.e. Φc ⊗ Φc (tensorChannel); reason: as in the proof (‖Φc ⊗ Φc − (Ξ∘Φ) ⊗ (Ξ∘Φ)‖⋄)
-- source:
--   D. Sutter, V. B. Scholz, A. Winter, R. Renner, Approximate Degradable Quantum Channels, arXiv:1412.0980v3, Unnumbered claim, Section 5.A, p. 14 (two-copy degradability parameter), p. 14 (PDF 14)

import Mathlib
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel
import Definitions.hex_93.hex_a5.Def_WildeQIT_diamondNorm
import Definitions.hex_06.hex_80.Def_ZeroCapacityChannels_Basics
import Definitions.hex_23.hex_a8.Def_ZeroCapacityChannels_coherentInfo
import Definitions.hex_2f.hex_e5.Def_ZeroCapacityChannels_privateInfo
import Definitions.hex_37.hex_64.Def_ApproxDegradable_binEnt
import Definitions.hex_fd.hex_e2.Def_ApproxDegradable_Channels
import Definitions.hex_f5.hex_5b.Def_ApproxDegradable_Degradable
import Definitions.hex_16.hex_03.Def_ApproxDegradable_epsParams

open Matrix WildeQIT ZeroCapacityChannels

namespace ApproxDegradable

/-- **Unnumbered claim, Section 5.A, p. 14** (two-copy degradability parameter),
arXiv:1412.0980v3: for every channel `Φ`, `ε_{Φ⊗Φ} ≤ 2 ε_Φ`, where `Φ ⊗ Φ` is dilated by
`V ⊗ V` (complement `Φc ⊗ Φc`) and `ε_{Φ⊗Φ}` is the infimum over channels
`Ξ : S(B ⊗ B) → S(E ⊗ E)`. -/
theorem eps_tensor_two_le {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    [Nonempty a] (N : QChannel a b) :
    epsDeg (tensorChannel N N) ≤ 2 * epsDeg N := by sorry

end ApproxDegradable
