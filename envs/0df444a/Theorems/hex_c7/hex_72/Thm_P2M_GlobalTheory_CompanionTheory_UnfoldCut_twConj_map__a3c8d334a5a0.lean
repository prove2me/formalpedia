-- Prove2me | Theorems.hex_c7.hex_72.Thm_P2M_GlobalTheory_CompanionTheory_UnfoldCut_twConj_map__a3c8d334a5a0
-- name    : P2M_GlobalTheory_CompanionTheory_UnfoldCut_twConj_map__a3c8d334a5a0
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:36:45.097178+00:00
-- url     : https://prove2.me/theorems/c772bb2f-0aea-563a-bb90-7f4833e65fee
-- title:
--   P2 M Global Theory Companion Theory Unfold Cut tw Conj map  a3c8d334a5a0: P2 M Global Theory Companion Theory Unfold Cut tw Conj map  a3c8d334a5a0
-- statement:
--   The P2 M Global Theory Companion Theory Unfold Cut tw Conj map  a3c8d334a5a0 construction uses the P2 M Global Theory Companion Theory Unfold Cut tw Conj map  a3c8d334a5a0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/T2SpaceAdelicGLCmField.lean#L26-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/T2SpaceAdelicGLCmField.lean#L26-L29

import Mathlib
import Definitions.hex_6f.hex_a2.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_OnlyIsotropic
import Definitions.hex_0f.hex_5a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_QuotVanish
import Definitions.hex_e7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNormalisedThetaSub
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_35.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfAdelicFourierSeparatingCharsVanish
import Definitions.hex_39.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteTwConjOfIsTest
import Definitions.hex_e1.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralTsumEnormNeTop
import Definitions.hex_2a.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OnlyStableSubspaces
import Definitions.hex_fa.hex_14.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_T2SpaceAdelicGLCmField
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
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc PositivityTheory.Rg.BcB
open scoped Pointwise ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnfoldCut
variable {D G : Type} [Group D] [Group G]

theorem P2M_GlobalTheory_CompanionTheory_UnfoldCut_twConj_map__a3c8d334a5a0 (ι : D →* G) (θD : Monoid.End D) (θ : Monoid.End G)
    (hθ : ∀ d, θ (ι d) = ι (θD d)) (g δ : D) :
    twConj θ (ι g) (ι δ) = ι (twConj θD g δ) := by sorry

alias «GlobalTheory».«CompanionTheory».«UnfoldCut».«twConj_map'» := P2M_GlobalTheory_CompanionTheory_UnfoldCut_twConj_map__a3c8d334a5a0
