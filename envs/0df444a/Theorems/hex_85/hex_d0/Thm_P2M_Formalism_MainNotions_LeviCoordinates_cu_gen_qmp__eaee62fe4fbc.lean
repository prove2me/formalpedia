-- Prove2me | Theorems.hex_85.hex_d0.Thm_P2M_Formalism_MainNotions_LeviCoordinates_cu_gen_qmp__eaee62fe4fbc
-- name    : P2M_Formalism_MainNotions_LeviCoordinates_cu_gen_qmp__eaee62fe4fbc
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:04:02.164125+00:00
-- url     : https://prove2.me/theorems/85d0940c-a739-5396-9ccf-1fbc8706b938
-- title:
--   P2 M Formalism Main Notions Levi Coordinates cu gen qmp  eaee62fe4fbc: P2 M Formalism Main Notions Levi Coordinates cu gen qmp  eaee62fe4fbc
-- statement:
--   The P2 M Formalism Main Notions Levi Coordinates cu gen qmp  eaee62fe4fbc construction uses the P2 M Formalism Main Notions Levi Coordinates cu gen qmp  eaee62fe4fbc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CuspidalRangeOfReproUnipotent.lean#L473-L482
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CuspidalRangeOfReproUnipotent.lean#L473-L482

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
variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G] (μ : Measure G) [SFinite μ] [μ.IsMulLeftInvariant]

theorem P2M_Formalism_MainNotions_LeviCoordinates_cu_gen_qmp__eaee62fe4fbc (h : Measurable fun p : G × G => p.1 * p.2) (ν : Measure G) [SFinite ν] :
    Measure.QuasiMeasurePreserving (fun p : G × G => p.2 * p.1) (μ.prod ν) μ := by sorry

alias «Formalism».«MainNotions».«LeviCoordinates».«cu_gen_qmp'» := P2M_Formalism_MainNotions_LeviCoordinates_cu_gen_qmp__eaee62fe4fbc
