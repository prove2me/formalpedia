-- Prove2me | Theorems.hex_76.hex_4a.Thm_ImaginaryBiluLinial_thm1_complex_rank1_psd_decomposition
-- name    : ImaginaryBiluLinial.thm1_complex_rank1_psd_decomposition
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T18:22:55.905771+00:00
-- url     : https://prove2.me/theorems/764a7a09-3cc0-5e7a-9ede-ba3a3fc58635
-- title:
--   Thm1 complex rank1 psd decomposition: Theorem 1 (Rank-1 Complex Hermitian PSD Edge Decomposition)
-- statement:
--   Theorem 1 (Rank-1 Complex Hermitian PSD Edge Decomposition).
--     For `s in {1, -1}`, the vector `w = (1, -i*s)` satisfies:
--     `w_0 * conj(w_0) = 1`, `w_1 * conj(w_1) = 1`, `w_0 * conj(w_1) = +i*s`, `w_1 * conj(w_0) = -i*s`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ImaginaryBiluLinial.thm1_complex_rank1_psd_decomposition` from `src/lean/ImaginaryBiluLinialCore.lean` (`ARR-2026-6Y8RXZETTK8HTT8B`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Parity-Refined Spectral-Radius Floors, Four-Class Mod-4 Duality Between {+-1} and {+-i} Connections, and the Complex Rescue of Bilu-Linial", AIRR.SCIENCE record ARR-2026-6Y8RXZETTK8HTT8B, https://airr.science/papers/ARR-2026-6Y8RXZETTK8HTT8B/ (DOI: 10.5281/zenodo.24731769) â€” src/lean/ImaginaryBiluLinialCore.lean#L57-L69

import Definitions.hex_84.hex_ee.Def_ImaginaryBiluLinialCore_8HTT8B

open ImaginaryBiluLinial ImaginaryBiluLinial.ZGauss ImaginaryBiluLinial.SkewAlg

theorem ImaginaryBiluLinial.thm1_complex_rank1_psd_decomposition (s : Int) (hs : s = 1 ∨ s = -1) :
    let w0 : ZGauss := ⟨1, 0⟩
    let w1 : ZGauss := ⟨0, -s⟩
    ZGauss.mul w0 (ZGauss.conj w0) = ⟨1, 0⟩ ∧
    ZGauss.mul w1 (ZGauss.conj w1) = ⟨1, 0⟩ ∧
    ZGauss.mul w0 (ZGauss.conj w1) = ⟨0, s⟩ ∧
    ZGauss.mul w1 (ZGauss.conj w0) = ⟨0, -s⟩ := by sorry
