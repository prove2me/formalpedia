-- Prove2me | Theorems.hex_c7.hex_36.Thm_stoppedExcursionIntensityCore
-- name    : stoppedExcursionIntensityCore
-- status  : Open
-- author  : @WillR
-- created : 2026-12-02T12:49:15.600246+00:00
-- url     : https://prove2.me/theorems/c736311d-07e3-57d6-9e56-1bebbe0d752c
-- title:
--   stoppedExcursionIntensityCore
-- statement:
--   Automatically extracted helper theorem stoppedExcursionIntensityCore from oversized parent candidate dd7399f0f0935d3f9b54d850978da3cf11039de894fb60102c0c9ca124b9d9c5.
-- source:
--   candidate-decomposition:bb6645a7-4533-5be4-beda-a7c29f43bffd:dd7399f0f0935d3f9b54d850978da3cf11039de894fb60102c0c9ca124b9d9c5

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Definitions.hex_c2.hex_31.Def_SurvivalLaw
import Definitions.hex_4f.hex_4c.Def_SimpleExcursionConfiguration
import Definitions.hex_96.hex_40.Def_TerminalConsistency
import Definitions.hex_f8.hex_fd.Def_StrictTailRegeneration
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set

section StoppedRegenerativeCharacterisation
variable {Omega : Type} [MeasurableSpace Omega]
variable (P : Measure Omega) [IsProbabilityMeasure P]
variable (life : Omega → WithTop NNReal)
variable (term : Omega → Option ExcursionMarkV2)
variable (config : Omega → Measure (NNReal × ExcursionMarkV2))
variable (hLife : Measurable life) (hTerm : Measurable term) (hConfig : Measurable config)
variable (q : Real) (hq : 0 ≤ q)
variable (hSurv : SurvivalLaw P life q)
variable (hPoints : SimpleExcursionConfiguration P life config)
variable (hTerminal : TerminalConsistency P life term)
variable (hReg : StrictTailRegeneration P life term config)
theorem stoppedExcursionIntensityCore
  (hLife' : Measurable life) (hTerm' : Measurable term) (hConfig' : Measurable config)
  (hSurv' : SurvivalLaw P life q)
  (hPoints' : SimpleExcursionConfiguration P life config)
  (hTerminal' : TerminalConsistency P life term)
  (hReg' : StrictTailRegeneration P life term config) :
  ∃ n : Measure ExcursionMarkV2, SigmaFinite n ∧
    MeasurableSet {z : ExcursionMarkV2 | excursionLifetimeV2 z = ⊤} ∧
    n {z : ExcursionMarkV2 | excursionLifetimeV2 z = ⊤} = ENNReal.ofReal q := by sorry
end StoppedRegenerativeCharacterisation
