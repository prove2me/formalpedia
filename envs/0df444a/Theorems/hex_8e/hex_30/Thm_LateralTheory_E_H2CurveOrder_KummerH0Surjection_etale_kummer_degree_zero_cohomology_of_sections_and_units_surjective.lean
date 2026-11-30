-- Prove2me | Theorems.hex_8e.hex_30.Thm_LateralTheory_E_H2CurveOrder_KummerH0Surjection_etale_kummer_degree_zero_cohomology_of_sections_and_units_surjective
-- name    : LateralTheory.E.H2CurveOrder.KummerH0Surjection.etale_kummer_degree_zero_cohomology_of_sections_and_units_surjective
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:35:59.109189+00:00
-- url     : https://prove2.me/theorems/8e30b9b9-8fb5-586b-a6bd-d7354ac4932a
-- title:
--   Kummer H0 Surjection: etale kummer degree zero cohomology of sections and units surjective
-- statement:
--   The Kummer H0 Surjection construction uses the etale kummer degree zero cohomology of sections and units surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerSequence/KummerH0Surjection.lean#L110-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerSequence/KummerH0Surjection.lean#L110-L126

import Definitions.hex_16.hex_5d.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumSeqPf
import Definitions.hex_19.hex_f0.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_KummerH0Surjection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4 LateralTheory.E.H2CurveOrder.LeafKumSeqPf
open CochainComplex CochainComplex.HomComplex
open LateralTheory LateralTheory.E LateralTheory.E.H2CurveOrder LateralTheory.E.H2CurveOrder.KummerH0Surjection

theorem LateralTheory.E.H2CurveOrder.KummerH0Surjection.etale_kummer_degree_zero_cohomology_of_sections_and_units_surjective (hS : LeafKumSecSurj) (hN : EtaleDegreeZeroCohomologyNaturallyIsoToSections) (hG : LeafGmSecSurj) :
    LateralTheory.E.H2CurveOrder.LeafKumSeqPf.KummerUnitsSurjectH0 := by sorry
