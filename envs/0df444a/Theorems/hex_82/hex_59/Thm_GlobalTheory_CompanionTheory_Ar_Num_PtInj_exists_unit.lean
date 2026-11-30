-- Prove2me | Theorems.hex_82.hex_59.Thm_GlobalTheory_CompanionTheory_Ar_Num_PtInj_exists_unit
-- name    : GlobalTheory.CompanionTheory.Ar.Num.PtInj.exists_unit
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T09:59:55.909423+00:00
-- url     : https://prove2.me/theorems/8259ec73-de02-5fc7-8c36-a9863f2d3e7a
-- title:
--   Pt Inj: exists unit
-- statement:
--   The Pt Inj construction uses the exists unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/ValMulLeOfCyclicKer.lean#L422-L446
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/ValMulLeOfCyclicKer.lean#L422-L446

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_fb.hex_b5.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_PolarisedFlagStatement
import Definitions.hex_23.hex_44.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HopfOrderLatticeBaseStatement
import Definitions.hex_94.hex_49.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HasFinColengthOfHasLen
import Definitions.hex_72.hex_d9.Def_ReciprocityTheory_DualLattices_HasLenCokerDet
import Definitions.hex_d8.hex_1a.Def_ReciprocityTheory_DualLattices_MemAugIdeal
import Definitions.hex_44.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ValMulLeOfCyclicKer
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.GR ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.PtInj

theorem GlobalTheory.CompanionTheory.Ar.Num.PtInj.exists_unit {o C : Type} [CommRing o] [Field C] [Algebra o C] (RC : Subalgebra o C)
    (v : Valuation C NNReal) (hRC : ∀ c, c ∈ RC ↔ v c ≤ 1) (p : ℕ) (hp1 : v (p : C) < 1)
    (F : Type) [Field F] [Fintype F] [DecidableEq F] [CharP F p] :
    ∃ u : RC, algebraMap RC C u = (Fintype.card Fˣ : C)⁻¹ ∧ (Fintype.card Fˣ : C) ≠ 0 := by sorry
