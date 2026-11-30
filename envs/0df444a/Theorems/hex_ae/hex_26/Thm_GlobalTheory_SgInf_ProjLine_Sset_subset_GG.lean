-- Prove2me | Theorems.hex_ae.hex_26.Thm_GlobalTheory_SgInf_ProjLine_Sset_subset_GG
-- name    : GlobalTheory.SgInf.ProjLine.Sset_subset_GG
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T06:53:19.522994+00:00
-- url     : https://prove2.me/theorems/ae26f63a-0f07-54d2-84e8-5713ab8fe1f4
-- title:
--   Proj Line: Sset subset GG
-- statement:
--   The Proj Line construction uses the Sset subset GG property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselModelProjectorOnLine.lean#L20-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselModelProjectorOnLine.lean#L20-L22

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

theorem GlobalTheory.SgInf.ProjLine.Sset_subset_GG {k r : ℕ} (z : Fin (2 * r + k + 1) → ℂ) : Sset k r z ⊆ GG k r := by sorry
