-- Prove2me | Theorems.hex_70.hex_e7.Thm_PbitQKD_rhoH_choi_form
-- name    : PbitQKD.rhoH_choi_form
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:08:01.386401+00:00
-- url     : https://prove2.me/theorems/70e7b22c-fa9d-56aa-bee8-7058c29120db
-- title:
--   Sec. IV, property (1) (corrected: Eq. (14) Bell states) — $\rho_H$ has maximally mixed $AA'$ marginal and is the Choi state of a channel on $BB'$
-- statement:
--   For all $p,\kappa\in[0,1]$:
--
--   (a) $\operatorname{Tr}_{BB'}\rho_H(p,\kappa)=I_{AA'}/4$;
--
--   (b) there is a quantum channel $\mathcal N$ on Bob's $BB'$ (Kraus form) with $\rho_H(p,\kappa)=(I_{AA'}\otimes\mathcal N_{BB'})(\Phi_{AB}\otimes\Phi_{A'B'})$.
--
--   Differences from the source:
--   - correction: Eq. (14) prints |ψ_{2,3}⟩ = (|01⟩ ± |01⟩)/√2 → bell 2, bell 3 = (|01⟩ ± |10⟩)/√2 (the Bell states); reason: evidence: Eq. (19) requires |00⟩, |11⟩, ψ2, ψ3 orthonormal and the operational branches (σx_B Φ = ψ2) need the Bell states; the printed vectors are 0 and √2|01⟩, not a Bell basis
--   - generalization: ρH for the paper's parameters (p near √2/(1+√2), small κ) → every p, κ ∈ [0, 1]; reason: property (1) is stated for the ρH being defined; the statement covers that ρH and every other p, κ
--   - encoding: some channel N_{BB′} → a WildeQIT.QChannel (finite Kraus family, Σ K†K = I) applied as I_{AA′} ⊗ N; reason: finite-dimensional CPTP maps are exactly the Kraus channels
-- source:
--   Horodecki, Horodecki, Horodecki, Leung, Oppenheim, arXiv:quant-ph/0608195v4, Sec. IV, property (1) of ρH (p. 10), p. 10

import Mathlib
import Definitions.hex_df.hex_7a.Def_PbitQKD_RhoH
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel

open Matrix
open scoped Kronecker

namespace PbitQKD

/-- **Sec. IV, property (1) of `ρ_H`** (Horodecki, Horodecki, Horodecki, Leung, Oppenheim,
arXiv:quant-ph/0608195v4, p. 10). For all `p, κ ∈ [0, 1]`:
(a) `ρ_H(p, κ)` has the maximally mixed reduced state on Alice's `AA'`: `Tr_{BB'} ρ_H = I_{AA'}/4`;
(b) hence `ρ_H = (I_{AA'} ⊗ 𝒩_{BB'})(Φ_{AB} ⊗ Φ_{A'B'})` for some quantum channel `𝒩` on Bob's `BB'`
(given in Kraus form). -/
theorem rhoH_choi_form (p κ : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    traceBob (rhoH p κ) = ((1 / 4 : ℝ) : ℂ) • (1 : Matrix Q2 Q2 ℂ) ∧
    ∃ N : WildeQIT.QChannel Q2 Q2, applyBob N phiPhi = rhoH p κ := by sorry

end PbitQKD
