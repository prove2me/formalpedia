-- Prove2me | Theorems.hex_90.hex_9e.Thm_TriangleMagic_lemma_2
-- name    : TriangleMagic.lemma_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:29:58.228485+00:00
-- url     : https://prove2.me/theorems/909e8ee0-fe67-5ec5-be61-26f37133c0a9
-- title:
--   Lemma 2: a stabilizer state orthogonal to one member of a nearest-neighbour triple has equal overlaps with the other two
-- statement:
--   **Lemma 2.** Let $\psi_1,\psi_2,\psi_3$ be pure stabilizer states with $\mathrm{Tr}(\psi_i\psi_j)=1/2$ for all $i\ne j$. Then for every pure stabilizer state $\phi$ and every labelling $\{i,j,k\}=\{1,2,3\}$: if $\mathrm{Tr}(\psi_i\phi)=0$ then $\mathrm{Tr}(\psi_j\phi)=\mathrm{Tr}(\psi_k\phi)$.
--
--   Differences from the source:
--   - reading: "for any stabilizer state $\phi$" → for every pure stabilizer state $\phi$; reason: as in Lemma 1, the proof uses the normal form (A2) of a pure stabilizer state
--   - encoding: the triple $\psi_1,\psi_2,\psi_3$ and $\{i,j,k\}=\{1,2,3\}$; $n\ge1$ → a family `ψ : Fin 3 → Ket n` and pairwise distinct indices `i j k : Fin 3`; no restriction on $n$; reason: same statement; at $n=0$ the hypothesis $\mathrm{Tr}(\psi_i\psi_j)=1/2$ fails
--   - encoding: the traces $\mathrm{Tr}(AB)$ of products of Hermitian operators ($\mathrm{Tr}(\rho\psi)$, $\mathrm{Tr}(\psi_i\psi_j)$, $\mathrm{Tr}\rho^2$, $\mathrm{Tr}(W\rho)$) → their real parts `ovl A B = Re Tr(A B)` (`purity ρ = ovl ρ ρ`); reason: these traces are real, so taking the real part changes no instance
-- source:
--   Liu, Haug, Ye, Liu, Roth, arXiv:2512.16777v2, Lemma 2, p. 9

import Mathlib
import Definitions.hex_56.hex_be.Def_TriangleMagic_Basic

set_option autoImplicit false

open scoped Kronecker ComplexOrder

open QThermalClassical.Supplement

namespace TriangleMagic

/-- **Lemma 2** (arXiv:2512.16777v2, p. 9). Let `ψ₁, ψ₂, ψ₃` be three nearest-neighbour stabilizer
pure states (`Tr(ψᵢψⱼ) = 1/2` for `i ≠ j`). For every stabilizer pure state `ϕ` and every
labelling `{i, j, k} = {1, 2, 3}`, `Tr(ψᵢϕ) = 0` implies `Tr(ψⱼϕ) = Tr(ψₖϕ)`. -/
theorem lemma_2 {n : ℕ} (ψ : Fin 3 → Ket n) (φ : Ket n)
    (hψ : ∀ i, IsStabilizerState (ψ i)) (hφ : IsStabilizerState φ)
    (hnn : ∀ i j, i ≠ j → ovl (proj (ψ i)) (proj (ψ j)) = 1 / 2)
    (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (h0 : ovl (proj (ψ i)) (proj φ) = 0) :
    ovl (proj (ψ j)) (proj φ) = ovl (proj (ψ k)) (proj φ) := by sorry

end TriangleMagic
