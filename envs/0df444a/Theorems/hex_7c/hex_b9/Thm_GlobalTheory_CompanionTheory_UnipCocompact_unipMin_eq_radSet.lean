-- Prove2me | Theorems.hex_7c.hex_b9.Thm_GlobalTheory_CompanionTheory_UnipCocompact_unipMin_eq_radSet
-- name    : GlobalTheory.CompanionTheory.UnipCocompact.unipMin_eq_radSet
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T23:06:51.339119+00:00
-- url     : https://prove2.me/theorems/7cb991e6-8ef2-50dc-b7b8-ee09f343a7db
-- title:
--   Unip Cocompact: unip Min eq rad Set
-- statement:
--   The Unip Cocompact construction uses the unip Min eq rad Set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LinearIndependentOfIsWittFrame.lean#L18-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LinearIndependentOfIsWittFrame.lean#L18-L42

import Mathlib
import Definitions.hex_27.hex_62.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelCore
import Definitions.hex_92.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CocompactOfMemIffAdelic
import Definitions.hex_6b.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LinearIndependentOfIsWittFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR
open Formalism.UG (cT)
open scoped TensorProduct NNReal ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnipCocompact
open GlobalTheory.UnipFlagCore
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {r : ℕ}
omit [NumberField E]

theorem GlobalTheory.CompanionTheory.UnipCocompact.unipMin_eq_radSet (X : Matrix (Fin n) (Fin r) E) :
    unipMin σ J X = radSet σ J X Fin.val := by sorry
