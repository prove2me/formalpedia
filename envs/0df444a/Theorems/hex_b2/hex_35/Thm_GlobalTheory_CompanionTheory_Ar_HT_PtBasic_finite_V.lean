-- Prove2me | Theorems.hex_b2.hex_35.Thm_GlobalTheory_CompanionTheory_Ar_HT_PtBasic_finite_V
-- name    : GlobalTheory.CompanionTheory.Ar.HT.PtBasic.finite_V
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:49:49.399777+00:00
-- url     : https://prove2.me/theorems/b235bd2d-1458-5f46-85a1-f628e862f4e5
-- title:
--   Pt Basic: finite V
-- statement:
--   The Pt Basic construction uses the finite V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/TwoMulFinrank.lean#L88-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/TwoMulFinrank.lean#L88-L91

import Mathlib
import Definitions.hex_c1.hex_ee.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_OmStable
import Definitions.hex_97.hex_40.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TwoMulFinrank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HT
open Module NumberField
open GlobalTheory.CompanionTheory.Ar.HT.PtBasic
variable {C O : Type} [Field C] [CommRing O] [Algebra O C] {E : Type} [Field E] [NumberField E]
  {c : E ≃+* E} {κ : O} {N : ℕ}
  {V Ω : Type} [AddCommGroup V] [Module C V] [Module O V] [IsScalarTower O C V]
  [AddCommGroup Ω] [Module C Ω] [Module O Ω] [IsScalarTower O C Ω]
  (P : HTPoint C O c κ N V Ω)
include P

theorem GlobalTheory.CompanionTheory.Ar.HT.PtBasic.finite_V : Module.Finite C V := by sorry
