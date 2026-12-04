-- Prove2me | Theorems.hex_ca.hex_33.Thm_P2M_GlobalTheory_CompanionTheory_SliceFubini_twConj_mul__698daad188db
-- name    : P2M_GlobalTheory_CompanionTheory_SliceFubini_twConj_mul__698daad188db
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T17:55:15.83734+00:00
-- url     : https://prove2.me/theorems/ca339eb9-823b-54a6-8fd6-ffdd2c8e421c
-- title:
--   P2 M Global Theory Companion Theory Slice Fubini tw Conj mul  698daad188db: P2 M Global Theory Companion Theory Slice Fubini tw Conj mul  698daad188db
-- statement:
--   The P2 M Global Theory Companion Theory Slice Fubini tw Conj mul  698daad188db construction uses the P2 M Global Theory Companion Theory Slice Fubini tw Conj mul  698daad188db property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsQuotNormaliserIndicator.lean#L210-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsQuotNormaliserIndicator.lean#L210-L212

import Mathlib
import Definitions.hex_8f.hex_67.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_QuotIntegralZero
import Definitions.hex_a1.hex_81.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralNonnegNormaliserEq
import Definitions.hex_39.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteTwConjOfIsTest
import Definitions.hex_e1.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralTsumEnormNeTop
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_50.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BlockMahlerBound
import Definitions.hex_d7.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsQuotNormaliserIndicator
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Set
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4
open scoped ENNReal Pointwise
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SliceFubini
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem P2M_GlobalTheory_CompanionTheory_SliceFubini_twConj_mul__698daad188db {G : Type*} [Group G] (θ : Monoid.End G) (a b d : G) :
    twConj θ (a * b) d = twConj θ b (twConj θ a d) := by sorry

alias «GlobalTheory».«CompanionTheory».«SliceFubini».«twConj_mul'» := P2M_GlobalTheory_CompanionTheory_SliceFubini_twConj_mul__698daad188db
