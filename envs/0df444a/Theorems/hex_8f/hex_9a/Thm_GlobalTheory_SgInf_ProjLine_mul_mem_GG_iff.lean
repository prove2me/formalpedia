-- Prove2me | Theorems.hex_8f.hex_9a.Thm_GlobalTheory_SgInf_ProjLine_mul_mem_GG_iff
-- name    : GlobalTheory.SgInf.ProjLine.mul_mem_GG_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:54:19.61799+00:00
-- url     : https://prove2.me/theorems/8f9ab3b5-9c74-5bb7-84c1-536d0716a705
-- title:
--   Proj Line: mul mem GG iff
-- statement:
--   The Proj Line construction uses the mul mem GG iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselModelProjectorOnLine.lean#L14-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselModelProjectorOnLine.lean#L14-L18

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_a3.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselFunctionalStandardSideStatement
import Definitions.hex_87.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormIdentityBesselCoefficientQuotientStatement
import Definitions.hex_c0.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SmoothVectorsDenseInvariantStatement
import Definitions.hex_5f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselModelProjectorOnLine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.SgInf GlobalTheory.SgInf.ProjLine

theorem GlobalTheory.SgInf.ProjLine.mul_mem_GG_iff {k r : ℕ} {s x : Mat k r} (hs : s ∈ GG k r) : s * x ∈ GG k r ↔ x ∈ GG k r := by sorry
