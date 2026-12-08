-- Prove2me | Theorems.hex_56.hex_e7.Thm_GlobalTheory_CompanionTheory_PiVec_wt_facts
-- name    : GlobalTheory.CompanionTheory.PiVec.wt_facts
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T02:18:28.800181+00:00
-- url     : https://prove2.me/theorems/56e7e7bc-b19b-5a2a-b4a5-862c708cb87e
-- title:
--   Pi Vec: wt facts
-- statement:
--   The Pi Vec construction uses the wt facts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RedSizeRatGLMul.lean#L45-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RedSizeRatGLMul.lean#L45-L55

import Mathlib
import Definitions.hex_fb.hex_77.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdmissibleCoordinatesBoundedRise
import Definitions.hex_9e.hex_41.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RedSizeRatGLMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Rs PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.E1 PositivityTheory.Rg.BcB.Desc
open GroundTheory.Automorphic.Reduction (adelicBorel maxCompact posIdele diagUnits)
open scoped ENNReal
attribute [local instance] borelH
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PiVec
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.CompanionTheory.PiVec.wt_facts : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (x : H E n 0),
    (∀ γ : GL (Fin n) E, wt ((ratGL E n γ * x.1, x.2) : H E n 0) = wt x) ∧ 1 ≤ wt x ∧ wt x ≤ 1 + logSize x.1 := by sorry
