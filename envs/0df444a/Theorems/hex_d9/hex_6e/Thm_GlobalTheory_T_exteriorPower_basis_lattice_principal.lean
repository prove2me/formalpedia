-- Prove2me | Theorems.hex_d9.hex_6e.Thm_GlobalTheory_T_exteriorPower_basis_lattice_principal
-- name    : GlobalTheory.T.exteriorPower_basis_lattice_principal
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:26:50.813804+00:00
-- url     : https://prove2.me/theorems/d96e49ed-11b6-454e-9ae8-d507e5ba14e1
-- title:
--   T: exterior Power basis lattice principal
-- statement:
--   The T construction uses the exterior Power basis lattice principal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExteriorPowerBasisLatticePrincipalStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExteriorPowerBasisLatticePrincipalStatement.lean#L7-L8

import Mathlib
import Definitions.hex_6e.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExteriorPowerBasisLatticePrincipal
import Mathlib
import Definitions.hex_84.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SandwichMaps
import Definitions.hex_24.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExteriorPowerBasisLatticePrincipalStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exteriorPower_basis_lattice_principal : ∀ (C : Type) [Field C] (O : Type) [CommRing O] [Algebra O C] (V : Type) [AddCommGroup V] [Module C V] [Module O V] [IsScalarTower O C V] (N : ℕ) (b : Module.Basis (Fin N) C V), Module.finrank C (⋀[C]^N V) = 1 ∧ exteriorPower.ιMulti C N b ≠ 0 ∧ Submodule.span O {w : ⋀[C]^N V | ∃ x : Fin N → V, (∀ i, x i ∈ (Submodule.span O (Set.range b) : Set V)) ∧ w = exteriorPower.ιMulti C N x} = Submodule.span O {exteriorPower.ιMulti C N b} := by sorry
