-- Prove2me | Theorems.hex_8a.hex_5d.Thm_GlobalTheory_T_hodge_kernel_image_lattice
-- name    : GlobalTheory.T.hodge_kernel_image_lattice
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:22:13.108281+00:00
-- url     : https://prove2.me/theorems/8a5de705-cf22-5eaa-8e88-84aeac196b87
-- title:
--   T: hodge kernel image lattice
-- statement:
--   The T construction uses the hodge kernel image lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/HodgeKernelImageLatticeStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/HodgeKernelImageLatticeStatement.lean#L7-L8

import Mathlib
import Definitions.hex_9e.hex_37.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HodgeKernelImageLattice
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_fb.hex_b5.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_PolarisedFlagStatement
import Definitions.hex_a8.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HodgeKernelImageLatticeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.GR ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.hodge_kernel_image_lattice : ∀ {o C : Type} [CommRing o] [Field C] [Algebra o C] (RC : Subalgebra o C) (p : ℕ) {F : Type} [Zero F] [Fintype F] {n : ℕ} {Sg : Type} {r s : Sg → ℕ} (D : LieLatticeData C F n Sg r s) (w : C) (χ : Sg → F → C) (τ : Sg), w ≠ 0 → mulLat w (stdLat RC _) ≤ D.af RC p (χ τ) → D.af RC p (χ τ) ≤ stdLat RC _ → ∀ (ht : (Fin n → C) →ₗ[C] (Fin (s τ) → C)) (hb : (Fin (r τ) → C) →ₗ[C] (Fin n → C)), Function.Injective hb → LinearMap.range hb = LinearMap.ker ht → (stdLat RC _).map ht.toAddMonoidHom = D.omHT τ → (stdLat RC _).comap hb.toAddMonoidHom = D.W τ → (D.hh RC p (χ τ)).map ht.toAddMonoidHom = D.om τ → (D.hh RC p (χ τ)).comap hb.toAddMonoidHom = divLat w (D.lie τ) → (∀ b c, (b, c) ∈ D.Del τ ↔ w • b ∈ stdLat RC _ ∧ c - ht b ∈ D.omHT τ) → (∀ a b, (a, b) ∈ D.Gam τ ↔ w • a ∈ D.W τ ∧ b - hb a ∈ stdLat RC _) → D.imH RC p τ (χ τ) = D.om τ ∧ D.kerH RC p τ (χ τ) = divLat w (D.lie τ) := by sorry
