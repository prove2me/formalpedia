-- Prove2me | Theorems.hex_74.hex_76.Thm_GlobalTheory_CompanionTheory_PiVec_redSize_nonneg
-- name    : GlobalTheory.CompanionTheory.PiVec.redSize_nonneg
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T02:17:58.653906+00:00
-- url     : https://prove2.me/theorems/74769887-03dd-5c2b-bd1b-ba9ca32aca94
-- title:
--   Pi Vec: red Size nonneg
-- statement:
--   The Pi Vec construction uses the red Size nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RedSizeRatGLMul.lean#L31-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RedSizeRatGLMul.lean#L31-L32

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

theorem GlobalTheory.CompanionTheory.PiVec.redSize_nonneg {n : ℕ} (g : GA E n) : 0 ≤ redSize g := by sorry
