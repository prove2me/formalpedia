-- Prove2me | Theorems.hex_72.hex_8f.Thm_P2M_Formalism_MainNotions_LeviCoordinates_cu_qmp__091addd8b3e6
-- name    : P2M_Formalism_MainNotions_LeviCoordinates_cu_qmp__091addd8b3e6
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:03:05.127053+00:00
-- url     : https://prove2.me/theorems/728f9a09-18d1-532b-b18a-87caeabd7b84
-- title:
--   P2 M Formalism Main Notions Levi Coordinates cu qmp  091addd8b3e6: P2 M Formalism Main Notions Levi Coordinates cu qmp  091addd8b3e6
-- statement:
--   The P2 M Formalism Main Notions Levi Coordinates cu qmp  091addd8b3e6 construction uses the P2 M Formalism Main Notions Levi Coordinates cu qmp  091addd8b3e6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CuspidalRangeOfReproUnipotent.lean#L491-L493
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CuspidalRangeOfReproUnipotent.lean#L491-L493

import Definitions.hex_d5.hex_fe.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalFunctionIntegrableOfLocal
import Definitions.hex_7a.hex_0a.Def_Formalism_FlagUnipotentLattices_HalfDeltaL1Bound
import Definitions.hex_c3.hex_8b.Def_Formalism_FlagUnipotentLattices_KappaAssemblyOf
import Definitions.hex_f0.hex_b0.Def_Formalism_FlagUnipotentLattices_CuspThresholdBound
import Definitions.hex_39.hex_5e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CuspidalRangeOfReproUnipotent
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
attribute [instance] cu_NObj.sN cu_NObj.sNf

theorem P2M_Formalism_MainNotions_LeviCoordinates_cu_qmp__091addd8b3e6 (X : CData) (hmul : cu.MeasMul X) (hL : (cu_mu X).IsMulLeftInvariant) (ν : Measure X.I.GA) [SFinite ν] :
    Measure.QuasiMeasurePreserving (fun p : X.I.GA × X.I.GA => p.2 * p.1) ((cu_mu X).prod ν) (cu_mu X) := by sorry

alias «Formalism».«MainNotions».«LeviCoordinates».«cu_qmp'» := P2M_Formalism_MainNotions_LeviCoordinates_cu_qmp__091addd8b3e6
