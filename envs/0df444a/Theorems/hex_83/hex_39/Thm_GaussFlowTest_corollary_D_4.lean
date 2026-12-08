-- Prove2me | Theorems.hex_83.hex_39.Thm_GaussFlowTest_corollary_D_4
-- name    : GaussFlowTest.corollary_D_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:41:00.11348+00:00
-- url     : https://prove2.me/theorems/8339d4eb-f49d-55f9-82ca-77b100666acf
-- title:
--   Corollary D.4 — the Table V coefficients are attained: $d_T(\psi_t)=t$, $R_{T,q}(\psi_t)=\lambda_{T,q}t^2+O_q(t^3)$
-- statement:
--   For every $q\ge2$ and each row of Table V ($G_F^\sigma$ with inputs of parity $\sigma$, $G_F$, $S$: at least four fermionic modes; $C$, $G_0$, and $G$ for $q\ge3$: at least one bosonic mode) there are a constant $C_q$ and $t_0>0$, independent of the number of modes, and unit states $\psi_t$ ($0\le t<t_0$) with $d_T(\psi_t)=t$ and $|R_{T,q}(\psi_t)-\lambda_{T,q}t^2|\le C_qt^3$ (D.36).
--
--   Differences from the source:
--   - reading: 'whenever the required modes and particle-number sector are available' → at least the modes of the paper's examples: $n\ge4$ fermionic modes, $n\ge1$ bosonic modes; reason: the proof's examples (four fermions above the vacuum, two orbital replacements, four/two/three photons) need exactly these
--   - encoding: $O_q(t^3)$ as $t\to0^+$ → an explicit bound $C_qt^3$ on $[0,t_0)$ with $C_q,t_0$ chosen before $n$; reason: the meaning of $O_q$ uniform over the number of modes
-- source:
--   arXiv:2609.40270v1, Corollary D.4, p. 28

import Definitions.hex_1d.hex_1d.Def_GaussFlowTest_Boson
import Definitions.hex_6f.hex_64.Def_GaussFlowTest_Fermion

namespace GaussFlowTest

open GaussTesting FermiCap.Gaussian Asymptotics
/-- **Corollary D.4** (sharpness of the rejection coefficients), arXiv:2609.40270v1, p. 28.
For each row of Table V there are unit states `ψ_t` with `d_T(ψ_t) = t` and
`R_{T,q}(ψ_t) = λ_{T,q} t² + O_q(t³)` as `t → 0⁺` (D.36), whenever the modes of the paper's examples
are available (four fermionic modes for `G_F^σ, G_F` and `S`, one bosonic mode for `C, G0, G`); the
constant and the range `[0, t₀)` depend only on `q`, not on the number of modes. -/
theorem corollary_D_4 (q : ℕ) (hq : 2 ≤ q) :
    (∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ n, 4 ≤ n → ∀ σ : Fin 2, ∃ ψ : ℝ → Ell2 (Qubits n), ∀ t ∈ Set.Ico 0 t₀,
      ‖ψ t‖ = 1 ∧ ψ t ∈ paritySector n σ ∧ distTo (ψ t) (GFsig n σ) = t ∧
        |rejProb (testGFq n q) (ψ t) - (q : ℝ) * (q - 1) / (q + 2) * t ^ 2| ≤ C * t ^ 3) ∧
    (∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ n, 4 ≤ n → ∃ ψ : ℝ → Ell2 (Qubits n), ∀ t ∈ Set.Ico 0 t₀,
      ‖ψ t‖ = 1 ∧ distTo (ψ t) (Gf n) = t ∧
        |rejProb (testGFq n q) (ψ t) - (q : ℝ) * (q - 1) / (q + 2) * t ^ 2| ≤ C * t ^ 3) ∧
    (∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ n, 4 ≤ n → ∃ ψ : ℝ → Ell2 (Qubits n), ∀ t ∈ Set.Ico 0 t₀,
      ‖ψ t‖ = 1 ∧ distTo (ψ t) (slaterSet n) = t ∧
        |rejProb (testSq n q) (ψ t) - (q : ℝ) * (q - 1) / (q + 1) * t ^ 2| ≤ C * t ^ 3) ∧
    (∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ n, 1 ≤ n → ∃ ψ : ℝ → Ell2 (Fin n → ℕ), ∀ t ∈ Set.Ico 0 t₀,
      ‖ψ t‖ = 1 ∧ distTo (ψ t) (Coh n) = t ∧
        |rejProb (testCq n q) (ψ t) - ((q : ℝ) - 1) * t ^ 2| ≤ C * t ^ 3) ∧
    (∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ n, 1 ≤ n → ∃ ψ : ℝ → Ell2 (Fin n → ℕ), ∀ t ∈ Set.Ico 0 t₀,
      ‖ψ t‖ = 1 ∧ distTo (ψ t) (Gb0 n) = t ∧
        |rejProb (testG0q n q) (ψ t) - (q : ℝ) * (q - 1) / (q + 2) * t ^ 2| ≤ C * t ^ 3) ∧
    (3 ≤ q → ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ n, 1 ≤ n → ∃ ψ : ℝ → Ell2 (Fin n → ℕ), ∀ t ∈ Set.Ico 0 t₀,
      ‖ψ t‖ = 1 ∧ distTo (ψ t) (Gb n) = t ∧
        |rejProb (testGq n q) (ψ t) - ((q : ℝ) - 1) * (q - 2) / q * t ^ 2| ≤ C * t ^ 3) := by sorry

end GaussFlowTest
