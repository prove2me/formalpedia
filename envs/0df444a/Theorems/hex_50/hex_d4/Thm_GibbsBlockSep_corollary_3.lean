-- Prove2me | Theorems.hex_50.hex_d4.Thm_GibbsBlockSep_corollary_3
-- name    : GibbsBlockSep.corollary_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:34:02.753004+00:00
-- url     : https://prove2.me/theorems/50d4f024-5558-578c-b183-0c0ec8495bbe
-- title:
--   Corollary 3 — spatial sudden death of localizable entanglement: $L^E_{A,C}(g_\beta)=0$ when $\mathrm{dist}(A,C)>C_\beta$
-- statement:
--   Let $H$ be a geometrically $r$-local ring Hamiltonian and $0\le\beta<\infty$. Let $A,C$ be nonempty disjoint regions of the ring whose distance exceeds $C_\beta$: $\min(|a-c|,N-|a-c|)>C_\beta$ for all $a\in A$, $c\in C$. Let $B$ be the rest of the ring. Let $E$ be any function on operators on $A\cup C$ that vanishes on unit-trace operators separable across $A:C$; every faithful bipartite entanglement measure qualifies. Then:
--
--   **(i)** Every measurement on $B$ whose POVM elements are finite sums of tensor products of single-site positive operators (every LOCC measurement on the single sites of $B$ is one) satisfies
--   $$\sum_{j:\,p_j>0}p_jE(\rho^{(j)}_{AC})=0.$$
--
--   **(ii)** $L^E_{A,C}(g_\beta)=0$.
--
--   Differences from the source:
--   - reading: H = Σ_j h_j is a Hamiltonian with local terms h_j (Hermiticity of the individual terms is not stated) → every local term h_j is Hermitian (RingHam.hermitian); reason: the local terms of a Hamiltonian are physical interactions; the restrictions H_Λ, H\k, H_{Λ\b} that the paper exponentiates and orders in the Loewner sense are only Hamiltonians when the terms are Hermitian
--   - generalization: P an LOCC POVM on the single sites B_i of B → any POVM on B whose elements are finite sums of tensor products of single-site PSD operators (SiteSepMeasurement); reason: every LOCC POVM on the sites of B has separable elements of this form, so the conclusion for this larger class implies the source's
--   - generalization: E any faithful bipartite entanglement measure → any E : operators on A ∪ C → ℝ with E(σ) = 0 for every unit-trace σ separable across A:C; reason: faithfulness includes E(separable state) = 0, the only property used; a faithful E satisfies the hypothesis
--   - reading: regions A, B, C of the chain with ρ_ABC = g_β → B is the complement of A ∪ C, so A ∪ B ∪ C is the whole ring; reason: L^E_{A,C}(g_β) evaluates (5) on the state of the whole ring
--   - reading: "the distance between regions A and C is larger than C_β" → every a ∈ A, c ∈ C have cyclic distance min(|a − c|, N − |a − c|) > C_β, with A, C nonempty; reason: the distance between two regions of the ring is the least distance between their sites
--   - encoding: L = sup_P Σ_j p_j E(ρ^{(j)}_{AC}) = 0, ρ^{(j)} ∝ tr_B(…) → clause (i): every average Σ_{j: p_j > 0} p_j E(ρ^{(j)}) is 0; clause (ii): the real sSup is 0. Outcomes with p_j = 0 are dropped; reason: clause (i) carries the content without depending on the conventions of sSup; a zero-probability outcome has no normalized post-measurement state
--   - encoding: sites 1, …, N of a ring, labels modulo N → Fin N with label z ↦ index (z − 1) mod N (siteOf); cyclic intervals cyc N a b; reason: Lean convention; the same sites and intervals
-- source:
--   Pilatowsky-Cameo, Styliaris, Bakshi, Malz, One-dimensional quantum Gibbs states in constant circuit depth, arXiv:2609.35973v1, Corollary 3, p. 3

import Mathlib
import Definitions.hex_7d.hex_96.Def_ThermalMPSChain_Chain
import Definitions.hex_28.hex_b3.Def_ThermalMPSChain_Hamiltonian
import Definitions.hex_db.hex_6e.Def_GibbsBlockSep_Ring
import Definitions.hex_15.hex_19.Def_GibbsBlockSep_Hamiltonian
import Definitions.hex_d2.hex_92.Def_GibbsBlockSep_Localizable

set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder

noncomputable section

namespace GibbsBlockSep

open Classical
open ThermalMPSChain

/-- Corollary 3 (arXiv:2609.35973v1, p. 3), spatial sudden death of localizable entanglement. If the
distance between the regions `A` and `C` exceeds `C_β`, no entanglement can be localized from the Gibbs
state by measurements on the single sites of `B` (the rest of the ring): (i) for every measurement,
separable across the single sites of `B`, the average `∑_j p_j E(ρ^{(j)}_{AC})` vanishes, and
(ii) `L^E_{A,C}(g_β) = 0`, for every `E` that vanishes on separable states (every faithful `E`). -/
theorem corollary_3 (N r : ℕ) [NeZero N] (H : RingHam N r) (β : ℝ) (hβ : 0 ≤ β) (A C : Finset (Fin N)) (hA : A.Nonempty) (hC : C.Nonempty) (hAC : Disjoint A C) (hdist : ∀ a ∈ A, ∀ c ∈ C, Cbeta r β < (cycDist N a c : ℝ)) (E : Matrix ((A ∪ C : Finset (Fin N)) → Fin 2) ((A ∪ C : Finset (Fin N)) → Fin 2) ℂ → ℝ) (hE : ∀ σ, IsSepAC A C σ → σ.trace = 1 → E σ = 0) :
    (∀ P : SiteSepMeasurement ((A ∪ C)ᶜ), avgEntanglement A C E P (H.gibbs β) = 0) ∧
      localizableEnt A C E (H.gibbs β) = 0 := by sorry

end GibbsBlockSep
