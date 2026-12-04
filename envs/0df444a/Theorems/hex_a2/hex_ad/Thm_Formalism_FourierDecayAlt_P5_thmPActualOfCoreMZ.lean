-- Prove2me | Theorems.hex_a2.hex_ad.Thm_Formalism_FourierDecayAlt_P5_thmPActualOfCoreMZ
-- name    : Formalism.FourierDecayAlt.P5.thmPActualOfCoreMZ
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T06:49:47.065664+00:00
-- url     : https://prove2.me/theorems/a2ad86a4-84b5-56d0-87f1-2b29ef3c2bd5
-- title:
--   P5: thm PActual Of Core MZ
-- statement:
--   The P5 construction uses the thm PActual Of Core MZ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SfiniteOfIsHaarOn.lean#L36-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SfiniteOfIsHaarOn.lean#L36-L37

import Definitions.hex_5d.hex_b1.Def_Formalism_HermitianCurvature_CompositeFormulaOfDensities
import Definitions.hex_7f.hex_de.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateSplitAssocMeasurePreserving
import Definitions.hex_cf.hex_37.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HerClassesOfPartsC
import Definitions.hex_b0.hex_9a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SfiniteOfIsHaarOn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd

theorem Formalism.FourierDecayAlt.P5.thmPActualOfCoreMZ (hZS : NF.ActualZetaSmooth) (hM : TopDensMeasAll) (hF : HerAnalyticFAll) : ThmPActual := by sorry
