-- Prove2me | Theorems.hex_72.hex_67.Thm_Formalism_MainNotions_AuxBlock8_Pf_St_caseE_arith
-- name    : Formalism.MainNotions.AuxBlock8.Pf.St.caseE_arith
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T18:46:05.342909+00:00
-- url     : https://prove2.me/theorems/7267a01c-8a54-55f4-8206-1d9d27390dbb
-- title:
--   St: case E arith
-- statement:
--   The St construction uses the case E arith property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/PartnerCountOfCentral.lean#L545-L560
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/PartnerCountOfCentral.lean#L545-L560

import Definitions.hex_d3.hex_f6.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_Conclusion1OfGainBoundAll
import Definitions.hex_1d.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_TsumTruncatedShiftLe
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_57.hex_36.Def_Development_AutomorphicArithmetic_OrbitLabellings_EvenAddOrderOfHPOfPowLe
import Definitions.hex_00.hex_c7.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_PartnerCountOfCentral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf Formalism.MainNotions.AuxBlock8.Pf.St
variable {D : D7} {L : SizeData₂ D}

theorem Formalism.MainNotions.AuxBlock8.Pf.St.caseE_arith (N n nd lx G w η c Nm S2 B1 E tN1 Pr1 kappaThresholdTwo C31 C bo Cw : ℝ)
    (hN : 1 ≤ N) (hnG : n ≤ N * G) (hnd : nd ≤ N * (C31 * lx)) (hw : 0 ≤ w) (hη : 0 ≤ η) (hc : 0 ≤ c)
    (hNm : 0 ≤ Nm) (hS2 : 0 ≤ S2) (hE : 0 ≤ E) (hPr1 : 0 ≤ Pr1) (hGw : Pr1 * G * w ≤ Cw)
    (htN1 : tN1 ≤ C * lx)
    (hbo : Pr1 * G * (η + c + Nm) + kappaThresholdTwo * B1 + 2 * G * c + 40 * C31 * lx * E + 3 ≤ bo) :
    Pr1 * n * (w + η + c + Nm) + (tN1 * N * S2 + kappaThresholdTwo * N * B1 + 2 * n * c + 1) + (40 * nd * E + 1) + 1 ≤
      N * (Cw + bo + C * lx * S2) := by sorry
