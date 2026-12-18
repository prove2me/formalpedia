-- Prove2me | Theorems.hex_b5.hex_6d.Thm_FoxmanQFT_lemma_4_19
-- name    : FoxmanQFT.lemma_4_19
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:19:17.6924+00:00
-- url     : https://prove2.me/theorems/b56dce01-94f5-5f17-9ad1-8316d638ccfd
-- title:
--   Lemma 4.19 — the Schur inner product orthogonalizes the Fourier basis
-- statement:
--   Let $A\in\{P_n(d),P_{n-1/2}(d),B_n(d),B_{r,s}(d)\}$ with $d$ in the semisimple range, with a Fourier basis in the orthogonal form $\rho(D^{\mathrm{op}})=\rho(D)^\dagger$ (5.25). Then
--   $$\langle E^\rho_{ij},E^\sigma_{kl}\rangle^{\mathrm{op}}_{\mathbf S}=m_\rho\,\delta_{\rho\sigma}\delta_{ik}\delta_{jl},$$
--   where $\langle a,b\rangle^{\mathrm{op}}_{\mathbf S}=\mathrm{Tr}(\mathbf S(a)^\dagger\mathbf S(b))$ and $m_\rho$ is the multiplicity of $\rho$ in the Schur representation.
--
--   Differences from the source:
--   - reading: a Fourier basis (Section 4.5) → a Fourier basis in the orthogonal form; reason: the proof needs S(E^ρ_ij)† = S(E^ρ_ji), which is the orthogonal form; the paper's bases are in it
--   - encoding: m_ρ, the multiplicity of ρ in S → the rank of S(E^ρ_ii); reason: E^ρ_ii is a primitive idempotent, so its image in S has dimension m_ρ
-- source:
--   Foxman, Nehoran, Ding, Efficient Quantum Fourier Transforms For Semisimple Algebras, arXiv:2605.05337v2, Lemma 4.19, p. 27

import Definitions.hex_2d.hex_e7.Def_FoxmanQFT_Diagrams

namespace FoxmanQFT

open SemisimpleQFT

/-- Lemma 4.19 (arXiv:2605.05337v2, p. 27): for `A ∈ {P_n(d), P_{n-1/2}(d), B_n(d), B_{r,s}(d)}`
(with `d` in the semisimple range) and a Fourier basis of `A` in the orthogonal form
`ρ(D^op) = ρ(D)†` (Section 5.4), the Schur inner product of two Fourier basis elements is
`⟨E^ρ_{ij}, E^σ_{kl}⟩^op_S = m_ρ δ_{ρσ} δ_{ik} δ_{jl}`, `m_ρ` the multiplicity of `ρ` in the Schur
representation. -/
theorem lemma_4_19 {n d : ℕ} {S : Set (Diagram n)} {Λ J : Type*} [Fintype J] [DecidableEq J]
    (F : FourierData (diagramAlgebra S d) Λ J) (hS : IsStdFamily n d S) (hF : IsOrthogonalForm F)
    (i j k l : J) (hij : F.lab i = F.lab j) (hkl : F.lab k = F.lab l) :
    schurInner d (F.E i j).1 (F.E k l).1 = if i = k ∧ j = l then (schurMult F i : ℂ) else 0 := by sorry

end FoxmanQFT
