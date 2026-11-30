-- Prove2me | Theorems.hex_6a.hex_9c.Thm_GlobalTheory_SgInf_AmpJ_psi_congr
-- name    : GlobalTheory.SgInf.AmpJ.psi_congr
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T05:05:17.427838+00:00
-- url     : https://prove2.me/theorems/6a9c1690-a637-4442-a003-b6a6a452f3d5
-- title:
--   Amp J: psi congr
-- statement:
--   The Amp J construction uses the psi congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AmplitudeEqAmpJAndBesselEqDoubleIntegral.lean#L62-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AmplitudeEqAmpJAndBesselEqDoubleIntegral.lean#L62-L64

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_74.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselSubgroupRepTwistedIsUnitaryRepStatement
import Definitions.hex_3f.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnimodularBesselSubgroupsUWNStatement
import Definitions.hex_74.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplitudeEqAmpJAndBesselEqDoubleIntegral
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
open GlobalTheory GlobalTheory.SgInf GlobalTheory.SgInf.AmpJ
variable {k r : ℕ}

theorem GlobalTheory.SgInf.AmpJ.psi_congr {z : Fin (2 * r + k + 1) → ℂ} {c : ℂ} {g g' : Mat k r} (h : ell k r z g = ell k r z g') :
    psi k r z c g = psi k r z c g' := by sorry
