-- Prove2me | Theorems.hex_bb.hex_e6.Thm_Cmp6_bcris_hom_ext_acris
-- name    : Cmp6.bcris_hom_ext_acris
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T04:37:02.065474+00:00
-- url     : https://prove2.me/theorems/bbe6332c-25cc-572b-8eac-250617e01df1
-- title:
--   Cmp6: bcris hom ext acris
-- statement:
--   The Cmp6 construction uses the bcris hom ext acris property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PeriodRingComparison/CrystallinePeriodRings/BcFrob.lean#L18-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PeriodRingComparison/CrystallinePeriodRings/BcFrob.lean#L18-L29

import Mathlib
import Definitions.hex_01.hex_d2.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_CrystallinePeriodRings_GammaEqDpow
import Definitions.hex_0b.hex_fd.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_CrystallinePeriodRings_AcrisNAlgebraMapAinf
import Definitions.hex_be.hex_a8.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_CrystallinePeriodRings_BcrisPlusHomAlgebraMap
import Definitions.hex_8f.hex_03.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Period
import Definitions.hex_e6.hex_43.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_ExistsMapEqOfPowMul
import Definitions.hex_77.hex_ce.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_FrobAinfMapFrobenius
import Definitions.hex_ad.hex_fe.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_AinfMapSurjective
import Definitions.hex_a7.hex_7b.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_CrystallinePeriodRings_BcFrob
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory.PAdicHodge
open Cmp6
variable (l : ℕ) [Fact l.Prime]

theorem Cmp6.bcris_hom_ext_acris {B : Type} [CommRing B] {f g : Reformulated.AutPerF.Bcris l (OC l) →+* B}
    (h : ∀ x : Reformulated.AutPerF.Acris l (OC l),
      f (algebraMap (Reformulated.AutPerF.Acris l (OC l)) (Reformulated.AutPerF.Bcris l (OC l)) x) =
        g (algebraMap (Reformulated.AutPerF.Acris l (OC l)) (Reformulated.AutPerF.Bcris l (OC l)) x)) : f = g := by sorry
