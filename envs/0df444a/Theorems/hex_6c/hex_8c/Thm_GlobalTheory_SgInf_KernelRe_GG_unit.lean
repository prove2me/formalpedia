-- Prove2me | Theorems.hex_6c.hex_8c.Thm_GlobalTheory_SgInf_KernelRe_GG_unit
-- name    : GlobalTheory.SgInf.KernelRe.GG_unit
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T06:06:34.969132+00:00
-- url     : https://prove2.me/theorems/6c8c8c70-deef-5363-9a0b-a92f7c1f11d9
-- title:
--   Kernel Re: GG unit
-- statement:
--   The Kernel Re construction uses the GG unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselFunctionalStandardSide.lean#L23-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselFunctionalStandardSide.lean#L23-L23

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

theorem GlobalTheory.SgInf.KernelRe.GG_unit {a : Mat k r} (ha : a ∈ GG k r) : IsUnit a.det := by sorry
