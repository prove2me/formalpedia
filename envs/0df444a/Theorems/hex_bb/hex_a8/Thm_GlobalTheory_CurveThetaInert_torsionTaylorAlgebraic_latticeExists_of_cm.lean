-- Prove2me | Theorems.hex_bb.hex_a8.Thm_GlobalTheory_CurveThetaInert_torsionTaylorAlgebraic_latticeExists_of_cm
-- name    : GlobalTheory.CurveThetaInert.torsionTaylorAlgebraic_latticeExists_of_cm
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-09T19:10:14.492841+00:00
-- url     : https://prove2.me/theorems/bba8f92e-bed2-5778-b8b6-459079d85cd9
-- title:
--   Curve Theta Inert: torsion Taylor Algebraic lattice Exists of cm
-- statement:
--   The Curve Theta Inert construction uses the torsion Taylor Algebraic lattice Exists of cm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TorsionTaylorAlgebraicLatticeExistsOfCm.lean#L15-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TorsionTaylorAlgebraicLatticeExistsOfCm.lean#L15-L19

import Mathlib
import Definitions.hex_4f.hex_bd.Def_Formalism_LocalToGlobal_TorsionIntegrality_CMGoodModels_Statement
import Definitions.hex_99.hex_73.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsRepDict
import Definitions.hex_6c.hex_14.Def_Formalism_LocalToGlobal_InertKernelTheory_GenusOneModelExistsLattice
import Definitions.hex_86.hex_9c.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementJets
import Definitions.hex_dc.hex_5b.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementAlgT
import Definitions.hex_83.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AlgTAll
import Definitions.hex_2d.hex_61.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsRingEquivTranscendental
import Definitions.hex_56.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CurveDictOfCm
import Definitions.hex_86.hex_a4.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_FgStatus
import Definitions.hex_4e.hex_02.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_TorStatus
import Definitions.hex_61.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TorsionTaylorAlgebraicLatticeExistsOfCm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CurveThetaInert

theorem GlobalTheory.CurveThetaInert.torsionTaylorAlgebraic_latticeExists_of_cm (h2 : Formalism.L2.Th1.CM.CM2) :
    Formalism.L2.KerInert.AlgTAll ∧ Formalism.L2.KerInert.GenusOneModelExistsLattice ∧ Formalism.L2.KerInert.Rep.CurveDict := by sorry
