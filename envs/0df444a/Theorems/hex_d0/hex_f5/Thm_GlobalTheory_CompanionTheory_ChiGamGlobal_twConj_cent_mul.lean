-- Prove2me | Theorems.hex_d0.hex_f5.Thm_GlobalTheory_CompanionTheory_ChiGamGlobal_twConj_cent_mul
-- name    : GlobalTheory.CompanionTheory.ChiGamGlobal.twConj_cent_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T21:53:18.702922+00:00
-- url     : https://prove2.me/theorems/d0f57e07-59b5-5597-9843-b2b593e223f5
-- title:
--   Chi Gam Global: tw Conj cent mul
-- statement:
--   The Chi Gam Global construction uses the tw Conj cent mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwConjCentMul.lean#L12-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwConjCentMul.lean#L12-L17

import Mathlib
import Definitions.hex_0a.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_NonEllFlag
import Definitions.hex_1e.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwConjCentMul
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
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ChiGamGlobal

theorem GlobalTheory.CompanionTheory.ChiGamGlobal.twConj_cent_mul {G : Type} [Group G] (θ : Monoid.End G) {t δ : G} (x : G) (ht : twConj θ t δ = δ) :
    twConj θ (t * x) δ = twConj θ x δ := by sorry
