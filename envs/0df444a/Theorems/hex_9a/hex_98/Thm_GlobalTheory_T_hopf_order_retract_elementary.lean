-- Prove2me | Theorems.hex_9a.hex_98.Thm_GlobalTheory_T_hopf_order_retract_elementary
-- name    : GlobalTheory.T.hopf_order_retract_elementary
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T14:09:01.982829+00:00
-- url     : https://prove2.me/theorems/9a9842d6-c601-5a4f-ac97-a36c0b53acb0
-- title:
--   T: hopf order retract elementary
-- statement:
--   The T construction uses the hopf order retract elementary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/HopfOrderRetractElementaryStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/HopfOrderRetractElementaryStatement.lean#L9-L10

import Mathlib
import Definitions.hex_fc.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HopfOrderRetractElementary
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_09.hex_51.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HopfOrderRetractElementaryStatement
import Theorems.hex_3d.hex_1d.Thm_GlobalTheory_CompanionTheory_Relay_hopf_order_retract_elementary

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open scoped Matrix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.hopf_order_retract_elementary : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (R : Type) [CommRing R] [Algebra R C], v.Integers R → v (p : C) < 1 → ∀ (N : Type) [AddCommGroup N] [Fintype N] [DecidableEq N], (∀ x : N, p • x = 0) → ∀ AA : HopfOrder (C := C) R N, ∀ (N' : Type) [AddCommGroup N'] [Fintype N'] [DecidableEq N'], ∀ (ι : N' →+ N) (π : N →+ N'), (∀ y, π (ι y) = y) → (∀ g ∈ AA.carrier, (fun x => g (ι (π x))) ∈ AA.carrier) → IsTight v p AA.carrier → IsTight v p (AA.carrier.map (LinearMap.funLeft R C (ι : N' → N))) := by sorry
