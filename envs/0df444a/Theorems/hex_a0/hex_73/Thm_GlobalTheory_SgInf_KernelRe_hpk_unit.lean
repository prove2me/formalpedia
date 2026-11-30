-- Prove2me | Theorems.hex_a0.hex_73.Thm_GlobalTheory_SgInf_KernelRe_hpk_unit
-- name    : GlobalTheory.SgInf.KernelRe.hpk_unit
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:06:37.313811+00:00
-- url     : https://prove2.me/theorems/a073ca2e-f9cf-5924-979d-10284045abaf
-- title:
--   Kernel Re: hpk unit
-- statement:
--   The Kernel Re construction uses the hpk unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselFunctionalStandardSide.lean#L20-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselFunctionalStandardSide.lean#L20-L21

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_32.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselSubgroupsClosedUnitaryWCompactStatement
import Definitions.hex_3f.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnimodularBesselSubgroupsUWNStatement
import Definitions.hex_db.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_WeilFormulaBesselUnitaryIntegrableStatement
import Definitions.hex_cf.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselFormalDegreeEqOfSchurOrthogonalityStatement
import Definitions.hex_79.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselInnerIntegralEqFormStatement
import Definitions.hex_da.hex_83.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegrableBesselCoefficientSmulEquivariantStatement
import Definitions.hex_f9.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselFunctionalStandardSide
import Theorems.hex_b1.hex_6e.Thm_Formalism_FourierDecayAlt_P_B2x2_hpk_unit
import Theorems.hex_38.hex_e1.Thm_Formalism_FourierDecayAlt_P_B2x3_hpk_unit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.SgInf GlobalTheory.SgInf.KernelRe
variable {k r : ℕ}

theorem GlobalTheory.SgInf.KernelRe.hpk_unit : IsUnit (Hpk k r).det := by sorry
