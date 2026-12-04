-- Prove2me | Theorems.hex_9d.hex_aa.Thm_GlobalTheory_PerfdLat_FirstLattice_exact_seq
-- name    : GlobalTheory.PerfdLat.FirstLattice.exact_seq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T22:42:16.463335+00:00
-- url     : https://prove2.me/theorems/9daad3c3-1143-5862-a4a6-6c42f24a3da5
-- title:
--   First Lattice: exact seq
-- statement:
--   The First Lattice construction uses the exact seq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsSMulRegularOfIsReflexive.lean#L18-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsSMulRegularOfIsReflexive.lean#L18-L66

import Mathlib
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
import Definitions.hex_6b.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InjectiveOfCompEqSmul
import Definitions.hex_bd.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PerfectoidLatticeSurjectiveProjectionStatement
import Definitions.hex_22.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSMulRegularOfIsReflexive
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory WittVector GlobalTheory GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.Published GlobalTheory.PerfdLat
open scoped ChangeOfRings Pointwise
open GlobalTheory GlobalTheory.PerfdLat GlobalTheory.PerfdLat.FirstLattice

theorem GlobalTheory.PerfdLat.FirstLattice.exact_seq : ∀ (p : ℕ) [Fact p.Prime] (D : PrismData p) (S : CycPerfd p) (G : PDivGroup p S.R) (c : ConstTate (eps S) G), Module.IsReflexive S.R G.dual.omega → (zeta S.ε 1 - 1) • c.W ≤ LinearMap.range c.alDual ∧ LinearMap.range c.alDual ≤ c.W ∧ LinearMap.range c.alDual ≤ H D c 0 ∧ LinearMap.range c.alDual ⊓ base S G.height = (zeta S.ε 1 - 1) • c.W ∧ (∀ y : G.dual.omega, (zeta S.ε 1 - 1) • y ∈ LinearMap.range c.al) ∧ ∀ pr : H D c 0 →ₗ[S.R] G.dual.omega, (∀ x : H D c 0, (zeta S.ε 1 - 1) • pr x = c.al (x : Fin G.height → S.R)) → ((base S G.height).comap (H D c 0).subtype).map pr = LinearMap.range c.al := by sorry
