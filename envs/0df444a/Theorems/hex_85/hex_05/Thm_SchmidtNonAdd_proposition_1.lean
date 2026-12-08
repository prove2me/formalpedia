-- Prove2me | Theorems.hex_85.hex_05.Thm_SchmidtNonAdd_proposition_1
-- name    : SchmidtNonAdd.proposition_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:27:07.306204+00:00
-- url     : https://prove2.me/theorems/85054e4a-43ff-5408-b848-b33e4534df22
-- title:
--   Proposition 1 — $\varphi_d\to\rho$ by DIO iff $d\Delta(\rho)-\rho\ge0$
-- statement:
--   Let $d,d'\in\mathbb N$ and let $\rho$ be a density matrix on $\mathbb C^{d'}$. There is a DIO map $\Lambda:M_d\to M_{d'}$ (CPTP with $\Lambda\circ\Delta_d=\Delta_{d'}\circ\Lambda$) with $\Lambda(\varphi_d)=\rho$, where $\varphi_d=|\varphi_d\rangle\langle\varphi_d|$, $|\varphi_d\rangle=d^{-1/2}\sum_{i<d}|i\rangle$, if and only if
--   $$d\,\Delta(\rho)-\rho\ \ge\ 0 .$$
--
--   Differences from the source:
--   - generalization: φ_d for a positive integer d → every d : ℕ, including d = 0; reason: at d = 0 both sides are false (a CPTP map from ℂ^0 outputs 0 ≠ ρ, and −ρ is not positive semidefinite), so the source's cases d ≥ 1 are unchanged
--   - encoding: CPTP map → published IsChannel (finite normalized Kraus family); reason: the same maps in finite dimension
-- source:
--   Q. Yue and E. Chitambar, The Zero-error Entanglement Cost is Highly Non-Additive, arXiv:1808.10516v1, Proposition 1, p. 4 (PDF p. 4)

import Mathlib
import Definitions.hex_a3.hex_ad.Def_SchmidtNonAdd_Coherence

open Filter Topology
open scoped Matrix ComplexOrder

noncomputable section

namespace SchmidtNonAdd

/-- arXiv:1808.10516v1, Proposition 1 (p. 4), Eq. (26): for a state `ρ` on `ℂ^{d'}`, some DIO
map `Λ : M_d → M_{d'}` sends `φ_d` to `ρ` if and only if `d Δ(ρ) − ρ ≥ 0`. -/
theorem proposition_1 (d d' : ℕ) (ρ : Matrix (Fin d') (Fin d') ℂ)
    (hρ : QAlgorithms.IsDensityMatrix ρ) :
    (∃ Λ : QAlgorithms.Superop (Fin d) (Fin d'), IsDIO Λ ∧ Λ (maxCoh d) = ρ) ↔
      ((d : ℂ) • dephase ρ - ρ).PosSemidef := by sorry

end SchmidtNonAdd
