-- Prove2me | Theorems.hex_c2.hex_e2.Thm_GlobalTheory_MeanPeriodClosed_two_log_brN
-- name    : GlobalTheory.MeanPeriodClosed.two_log_brN
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T04:12:01.488655+00:00
-- url     : https://prove2.me/theorems/c2e29187-cf62-5282-9dc1-8115b250b752
-- title:
--   Mean Period Closed: two log br N
-- statement:
--   The Mean Period Closed construction uses the two log br N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MeanLogPeriodChowlaSelberg.lean#L17-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MeanLogPeriodChowlaSelberg.lean#L17-L56

import Mathlib
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_d5.hex_72.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TopPlaceLogTheta
import Definitions.hex_ef.hex_39.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_PeriodRelations_Period
import Definitions.hex_e0.hex_07.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MeanLogPeriodConjugatesEqChowlaSelberg
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_ac.hex_72.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ExistsPowPrincipalFractionalIdeal
import Definitions.hex_b1.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeanLogPeriodChowlaSelberg
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_65.hex_de.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_B5_absNorm_inv_mul_different
import Theorems.hex_58.hex_2f.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_B5_br_b_spec
import Theorems.hex_f3.hex_1f.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_B5_br_finrank_E
import Theorems.hex_4b.hex_4f.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_B5_br_finrank_K
import Theorems.hex_39.hex_21.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_B5_br_meanLogOm_eq
import Theorems.hex_ee.hex_6b.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_B5_br_sqrt_sq
import Theorems.hex_df.hex_2c.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_B5_discr_K
import Theorems.hex_80.hex_1e.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_B5_discriminant_mod_four
import Theorems.hex_66.hex_47.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_B5_natAbs_discr_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.MeanPeriodClosed
open NumberField Formalism.BasicNotions
open Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5 (brN br_meanLogOm_eq br_b_spec absNorm_inv_mul_different natAbs_discr_eq
  discr_K discriminant_mod_four br_sqrt_sq br_finrank_K br_finrank_E)

theorem GlobalTheory.MeanPeriodClosed.two_log_brN (D : D7) :
    (2 / (Module.finrank ℚ D.host.E : ℝ)) * Real.log (brN D) =
      Real.log D.host.rdE - Real.log (Real.sqrt (D.host.d : ℝ)) := by sorry
