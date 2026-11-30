-- Prove2me | Theorems.hex_b1.hex_cf.Thm_GlobalTheory_SgInf_AmpJ_continuous_mulP
-- name    : GlobalTheory.SgInf.AmpJ.continuous_mulP
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T05:00:26.518482+00:00
-- url     : https://prove2.me/theorems/b1cf016a-0f39-567e-99e8-a27bdaac4eeb
-- title:
--   Amp J: continuous mul P
-- statement:
--   The Amp J construction uses the continuous mul P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AmplitudeEqAmpJAndBesselEqDoubleIntegral.lean#L173-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AmplitudeEqAmpJAndBesselEqDoubleIntegral.lean#L173-L174

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_74.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselSubgroupRepTwistedIsUnitaryRepStatement
import Definitions.hex_3f.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnimodularBesselSubgroupsUWNStatement
import Definitions.hex_74.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplitudeEqAmpJAndBesselEqDoubleIntegral
import Theorems.hex_59.hex_53.Thm_GlobalTheory_ProdHaar_continuous_mulP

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
noncomputable section
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.SgInf GlobalTheory.SgInf.AmpJ
variable {k r : ℕ}

theorem GlobalTheory.SgInf.AmpJ.continuous_mulP : Continuous (fun p : Mt k r × Mt k r => lmulM (Matrix.of p.1) p.2) := by sorry
