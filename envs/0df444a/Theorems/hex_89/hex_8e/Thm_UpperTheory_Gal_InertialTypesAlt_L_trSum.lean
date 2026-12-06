-- Prove2me | Theorems.hex_89.hex_8e.Thm_UpperTheory_Gal_InertialTypesAlt_L_trSum
-- name    : UpperTheory.Gal.InertialTypesAlt.L.trSum
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T23:22:22.771772+00:00
-- url     : https://prove2.me/theorems/898e7e47-ef45-57f4-8acb-3e7b5e741c4d
-- title:
--   L: tr Sum
-- statement:
--   The L construction uses the tr Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/RegularSemisimpleFibres/FrobeniusLocalPairs/TraceRangeEq.lean#L100-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/RegularSemisimpleFibres/FrobeniusLocalPairs/TraceRangeEq.lean#L100-L120

import Mathlib
import Definitions.hex_3a.hex_6b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RegularSemisimpleFibres_FrobeniusLocalPairs_LiftFactorization
import Definitions.hex_ba.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarIntegralNormalizedOpenCompactEqIntegralDiv
import Definitions.hex_1f.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevOpMemFixed
import Definitions.hex_1c.hex_e9.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RegularSemisimpleFibres_FrobeniusLocalPairs_TraceRangeEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory GlobalTheory.PRep GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets
open scoped Classical
open UpperTheory UpperTheory.Gal UpperTheory.Gal.InertialTypesAlt UpperTheory.Gal.InertialTypesAlt.L

theorem UpperTheory.Gal.InertialTypesAlt.L.trSum : TrSum := by sorry
