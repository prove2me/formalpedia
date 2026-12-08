-- Prove2me | Theorems.hex_95.hex_a3.Thm_YardMAC_Degradable_section_9_2_k_degradable
-- name    : YardMAC.Degradable.section_9_2_k_degradable
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:26:45.029311+00:00
-- url     : https://prove2.me/theorems/95a3eae9-1552-571c-8557-ad15c45366b8
-- title:
--   Section 9.2 — $k$ degradable channels: $I_c(A\rangle C^k)_\Omega\le\sum_iI_c(A_i\rangle C_i)_{\omega_i}$
-- statement:
--   Let $\mathcal N:A'\to C$ be a degradable channel between finite-dimensional systems with isometric extension $U:A'\to CE$, degradable for the complement $\mathcal N^c=\operatorname{Tr}_CU(\cdot)U^\dagger$ of this extension (some channel $\mathcal N^d:C\to E$ has $\mathcal N^c=\mathcal N^d\circ\mathcal N$). Let $k\ge1$ and let $|\Psi\rangle_{AA'^k}$ be any pure input, with $A$ a reference system of arbitrary finite dimension, giving rise to $|\Omega\rangle_{AC^kE^k}=U^{\otimes k}|\Psi\rangle$. Then
--   $$I_c(A\rangle C^k)_\Omega\le\sum_{i=1}^kI_c(A_i\rangle C_i)_{\omega_i},$$
--   where $A_i=AA'_1\cdots A'_{i-1}A'_{i+1}\cdots A'_k$ and $\omega_i^{A_iC_i}=\mathcal N_i(\Psi)$, with $\mathcal N_i$ the channel $\mathcal N$ acting on the $i$-th tensor factor only. Here $I_c(X\rangle Y)=H(Y)-H(XY)$ in bits, and the left side is evaluated on $\Omega_{AC^k}=(\mathrm{id}_A\otimes\mathcal N^{\otimes k})(\Psi)$. The inequality is for each fixed input; nothing is maximized.
--
--   Differences from the source:
--   - reading: Σ_i Ic(A1⟩Ci)_{ωi} → Σ_i Ic(Ai⟩Ci)_{ωi}; reason: index typo: the same sentence defines Ai = AA′1⋯A′i−1A′i+1⋯A′k and ωi^{AiCi}, and the two-channel case reads Ic(A1⟩C1) + Ic(A2⟩C2)
--   - reading: |Ω⟩_{ACnEn} → Ω on A C^k E^k; reason: n is the k of the same sentence (U^{⊗k}, A′^k)
--   - encoding: a channel N : A′ → C with a fixed isometric extension U : A′ → CE, N = Tr_E U(·)U†, N^c = Tr_C U(·)U† → an isometry U : Matrix (C × E) A′ ℂ (Uᴴ U = 1) with N = isoChannel U and N^c = isoComplement U; reason: every channel has an isometric extension (pp. 31–34), so quantifying over isometries U quantifies over all channels together with the extension the source fixes
--   - encoding: N degradable: N^c = N^d ∘ N for some channel N^d : C → E, N^c = Tr_C U → IsDegradable U: ∃ D with IsChannel D (a finite normalized Kraus family, i.e. CPTP) and isoComplement U X = D (isoChannel U X) for every operator X; reason: the source takes N^c for the same extension U that produces Ω (p. 125); equality on all operators is equality of linear maps
--   - encoding: A′^k, C^k, E^k and A_i = AA′1⋯A′i−1A′i+1⋯A′k → Fin k → A′ (and → C, → E); A_i as A × ({j // j ≠ i} → A′) via the regrouping splitAt i, ω_i = actOn U i (pureState Ψ); reason: relabelling of tensor factors; ω_{AC^k} = Tr_{E^k} Ω is idTensorSuperop (isoChannel (tensorPowIso U k)) (pureState Ψ)
-- source:
--   arXiv:quant-ph/0506050v1, Section 9.2 (k degradable channels), p. 125

import Mathlib
import Definitions.hex_33.hex_84.Def_YardMAC_Degradable_Channels

noncomputable section

namespace YardMAC.Degradable

open QAlgorithms

/-- §9.2 (k degradable channels), p. 125 (PDF 134). Let `N = Tr_E U(·)U† : A′ → C` be a
degradable channel with isometric extension `U : A′ → CE` (degradable for the complement of this
`U`). For every `k ≥ 1` and every pure input `|Ψ⟩` on `A A′^k` (reference `A` of arbitrary finite
dimension), with `Ω = U^{⊗k} Ψ`, `ω_{AC^k} = Tr_{E^k} Ω = (id_A ⊗ N^{⊗k})(Ψ)`:
`I_c(A⟩C^k)_Ω ≤ ∑ᵢ I_c(Aᵢ⟩Cᵢ)_{ωᵢ}`, where `ωᵢ = Nᵢ(Ψ)` applies `N` to the `i`-th input only and
`Aᵢ = A A′₁ ⋯ A′_{i−1} A′_{i+1} ⋯ A′_k`. Entropies in bits. -/
theorem section_9_2_k_degradable
    {A A' C E : Type*} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A']
    [Fintype C] [DecidableEq C] [Fintype E] [DecidableEq E]
    (U : Matrix (C × E) A' ℂ) (hU : IsIsometry U) (hdeg : IsDegradable U)
    (k : ℕ) (hk : 1 ≤ k) (Ψ : A × (Fin k → A') → ℂ) (hΨ : IsUnitVector Ψ) :
    coherentInfo (idTensorSuperop (isoChannel (tensorPowIso U k)) (pureState Ψ)) ≤
      ∑ i : Fin k, coherentInfo (actOn U i (pureState Ψ)) := by sorry

end YardMAC.Degradable
