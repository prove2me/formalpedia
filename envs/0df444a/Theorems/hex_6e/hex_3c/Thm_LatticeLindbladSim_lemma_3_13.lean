-- Prove2me | Theorems.hex_6e.hex_3c.Thm_LatticeLindbladSim_lemma_3_13
-- name    : LatticeLindbladSim.lemma_3_13
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:25:34.283286+00:00
-- url     : https://prove2.me/theorems/6e3c03bf-bf95-5466-b00d-8ede3da5e504
-- title:
--   Lemma 3.13 — excitation leakage bound ‖(I − Π^{≤m_f}) Û Π^{≤m_i}‖ ≤ e^{2δK} e^{m_i} e^{−m_f/2}
-- statement:
--   Let $H_S$ be finite-dimensional, $K\in\mathbb N$, $\delta\ge0$, $W_i$ system unitaries and $L_i$ system operators with $\|L_i\|\le1$, and $\hat U=\prod_{i=1}^KW_ie^{-i\sqrt\delta(L_i\sigma_i^\dagger+L_i^\dagger\sigma_i)}$ on $H_S\otimes(\mathbb C^2)^{\otimes K}$ (product in index order, left to right). For all $m_i,m_f\in\mathbb N$, $\|(I-\Pi^{\le m_f})\hat U\Pi^{\le m_i}\|\le e^{2\delta K}e^{m_i}e^{-m_f/2}$, where $\Pi^{\le m}$ projects onto at most $m$ ancillas in $|1\rangle$.
--
--   Differences from the source:
--   - reading: H_S ⊗ ((ℂ)²)^{⊗K}, H_S unspecified → H_S = ℂ^ι for an arbitrary finite type ι; '(ℂ)²' read as ℂ²; reason: H_S is the system of n qudits; the printed (ℂ)² is a typo
--   - encoding: δ (time step) → δ ≥ 0; reason: √δ is real only for δ ≥ 0
-- source:
--   arXiv:2609.36203v1, Lemma 3.13, p. 17

import Mathlib
import Definitions.hex_6a.hex_12.Def_LatticeLindbladSim_Model
import Definitions.hex_f0.hex_9c.Def_LatticeLindbladSim_Dilation
import Definitions.hex_29.hex_26.Def_LatticeLindbladSim_Collision

set_option autoImplicit false

open Matrix
open scoped Matrix Kronecker

namespace LatticeLindbladSim

/-- **Lemma 3.13** (arXiv:2609.36203v1, p. 17). Let `Û = ∏_{i=1}^K W_i e^{−i√δ(L_i σ_i† + L_i† σ_i)}` on
`H_S ⊗ (ℂ²)^{⊗K}` (product written left to right in the index order), with `W_i` system unitaries,
system operators `‖L_i‖ ≤ 1`, `σ_i` the lowering operator of ancilla `i` and `δ ≥ 0`. Then for all
`m_i, m_f ∈ ℕ`, `‖(I − Π^{≤m_f}) Û Π^{≤m_i}‖ ≤ e^{2δK} e^{m_i} e^{−m_f/2}`, `Π^{≤m}` the projector onto at
most `m` ancillas in `|1⟩`. -/
theorem lemma_3_13 {ι : Type} [Fintype ι] [DecidableEq ι] (K : ℕ) (W L : Fin K → Op ι)
    (hW : ∀ i, W i ∈ Matrix.unitaryGroup ι ℂ) (hL : ∀ i, opNorm (L i) ≤ 1) (δ : ℝ) (hδ : 0 ≤ δ)
    (mi mf : ℕ) :
    let Uhat : Op (ι × (Fin K → Fin 2)) :=
      (List.ofFn fun i : Fin K => (W i ⊗ₖ (1 : Op (Fin K → Fin 2))) *
        NormedSpace.exp ((-Complex.I * (Real.sqrt δ : ℂ)) • coupling (L i) i)).prod
    opNorm ((1 - excProj mf) * Uhat * excProj mi) ≤
      Real.exp (2 * δ * K) * Real.exp mi * Real.exp (-(mf : ℝ) / 2) := by sorry

end LatticeLindbladSim
