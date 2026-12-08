-- Prove2me | Theorems.hex_d4.hex_75.Thm_KeylQIT_TwoQubit_proposition_5_3_1
-- name    : KeylQIT.TwoQubit.proposition_5_3_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:24:09.127199+00:00
-- url     : https://prove2.me/theorems/d475292f-fbfd-5d22-b183-d441ca84e909
-- title:
--   Proposition 5.3.1 — the entanglement of formation of a Werner state in any dimension is $H\big(\tfrac12(1-\sqrt{1-\mathrm{tr}(F\rho)^2})\big)$ for $\mathrm{tr}(F\rho)<0$ and $0$ otherwise
-- statement:
--   Let $H$ be a Hilbert space of arbitrary finite dimension $d$ and $F$ the flip on $H\otimes H$. For every Werner state $\rho$ (a state with $[U\otimes U,\rho]=0$ for all unitaries $U$ on $H$), the entanglement of formation is $E_F(\rho)=H\big(\tfrac12(1-\sqrt{1-\mathrm{tr}(F\rho)^2})\big)$ if $\mathrm{tr}(F\rho)<0$, and $E_F(\rho)=0$ if $\mathrm{tr}(F\rho)\ge0$ (Eq. (5.39)), with $H$ the binary entropy in bits. Both cases are stated.
--
--   Differences from the source:
--   - encoding: states on finite dimensional Hilbert spaces H ⊗ K (H = ℂ², resp. ℂ^d) → complex matrices indexed by finite types (Fin 2 × Fin 2, resp. ι × ι with d = card ι); a state is QAlgorithms.IsDensityMatrix (PSD, trace 1); vectors are EuclideanSpace elements; reason: finite dimension; same instances
--   - reading: E_vN(ψ) = −tr(tr_H ρ ln tr_H ρ) printed with the natural logarithm in (5.3), p. 62 → E_vN in bits (−tr σ log₂ σ, σ = tr_H |ψ⟩⟨ψ|); reason: the book is inconsistent: (5.14)–(5.16), (5.24), (5.28), (5.39), (5.43) and Figures 5.1–5.3 use log₂ (E_F = 1 for a Bell state; E_F(ψ) = H(…) with H in bits in (5.15)); the stated formulas hold only in base 2
--   - encoding: E_F(ρ) = inf over decompositions ρ = Σ_j p_j |ψ_j⟩⟨ψ_j| into a convex sum of pure states (5.13) → real sInf of {Σ_j p_j E_vN(ψ_j)} over finite families (p_j ≥ 0, Σ p_j = 1, ‖ψ_j‖ = 1, ρ = Σ_j p_j |ψ_j⟩⟨ψ_j|); reason: for a density matrix the set is nonempty (spectral decomposition) and bounded below by 0, so the real infimum is the book's; attainment is not assumed
--   - encoding: Werner state: ρ ∈ S(H ⊗ H) with [U ⊗ U, ρ] = 0 for all unitaries U (p. 24) → IsWernerState ρ: IsDensityMatrix ρ ∧ ∀ U ∈ unitaryGroup, (U ⊗ U)ρ = ρ(U ⊗ U); flipOp the flip; reason: literal transcription
--   - encoding: tr(Fρ) (resp. tr(ρF̃)), a real number → real part of the trace; reason: F, F̃ and ρ are hermitian, so the trace is real
--   - encoding: binary entropy H(x) = −x log₂ x − (1 − x) log₂(1 − x) (5.16) → QAlgorithms.binEntropy2 x = Real.binEntropy x / Real.log 2 (0 log 0 = 0); reason: same function on [0, 1], where every argument in these statements lies
-- source:
--   Keyl, Fundamentals of Quantum Information Theory, arXiv:quant-ph/0202122v1, Proposition 5.3.1, p. 72

import Definitions.hex_f8.hex_8b.Def_KeylQIT_TwoQubit_Measures
import Definitions.hex_8f.hex_8f.Def_KeylQIT_TwoQubit_Symmetric

open scoped Matrix ComplexOrder

namespace KeylQIT.TwoQubit

/-- **Proposition 5.3.1** (Keyl, *Fundamentals of Quantum Information Theory*,
arXiv:quant-ph/0202122v1, Proposition 5.3.1, p. 72). Let `H = ℂ^d` be of arbitrary finite
dimension (`d = Fintype.card ι`). For any Werner state `ρ` on `H ⊗ H` (`[U ⊗ U, ρ] = 0` for all
unitaries `U`), with `F` the flip, the entanglement of formation is
`E_F(ρ) = H((1 − √(1 − tr(Fρ)²))/2)` if `tr(Fρ) < 0` and `E_F(ρ) = 0` if `tr(Fρ) ≥ 0`,
Eq. (5.39); `H` is the binary entropy in bits (5.16). -/
theorem proposition_5_3_1 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Matrix (ι × ι) (ι × ι) ℂ) (hρ : IsWernerState ρ) :
    ((flipOp * ρ).trace.re < 0 →
        entanglementOfFormation ρ =
          QAlgorithms.binEntropy2 ((1 - Real.sqrt (1 - (flipOp * ρ).trace.re ^ 2)) / 2)) ∧
      (0 ≤ (flipOp * ρ).trace.re → entanglementOfFormation ρ = 0) := by sorry

end KeylQIT.TwoQubit
