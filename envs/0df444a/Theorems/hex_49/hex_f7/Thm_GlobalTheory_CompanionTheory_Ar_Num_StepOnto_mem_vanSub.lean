-- Prove2me | Theorems.hex_49.hex_f7.Thm_GlobalTheory_CompanionTheory_Ar_Num_StepOnto_mem_vanSub
-- name    : GlobalTheory.CompanionTheory.Ar.Num.StepOnto.mem_vanSub
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T09:41:26.779362+00:00
-- url     : https://prove2.me/theorems/49f7c35f-1736-571c-b157-24afde1bc377
-- title:
--   Step Onto: mem van Sub
-- statement:
--   The Step Onto construction uses the mem van Sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/HopfOrderLatticeBase.lean#L100-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/HopfOrderLatticeBase.lean#L100-L104

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_fb.hex_b5.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_PolarisedFlagStatement
import Definitions.hex_d5.hex_5c.Def_ReciprocityTheory_DualLattices_ImportsBis
import Definitions.hex_eb.hex_39.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HopfOrderLatticeBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.GR ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.StepOnto

theorem GlobalTheory.CompanionTheory.Ar.Num.StepOnto.mem_vanSub {C F : Type} [Field C] [Field F] {n i : ℕ} (g : (Fin n → F) → C) :
    g ∈ (vanSub C F n i).toAddSubgroup ↔ ∀ x : Fin n → F, (∀ j : Fin n, i ≤ (j : ℕ) → x j = 0) → g x = 0 := by sorry
