-- Prove2me | Theorems.hex_65.hex_f9.Thm_GlobalTheory_PrescribedPoints_zeroLattice_subsingleton
-- name    : GlobalTheory.PrescribedPoints.zeroLattice_subsingleton
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T06:39:03.100682+00:00
-- url     : https://prove2.me/theorems/65f94f97-54bd-530c-bd7c-1b6e0729b27f
-- title:
--   Prescribed Points: zero Lattice subsingleton
-- statement:
--   The Prescribed Points construction uses the zero Lattice subsingleton property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ExistsLocalDataPrescribedPointsFlag.lean#L35-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ExistsLocalDataPrescribedPointsFlag.lean#L35-L36

import Mathlib
import Definitions.hex_9b.hex_db.Def_Formalism_LocalToGlobal_ProjectiveLattices_HasDataCondition
import Definitions.hex_c6.hex_66.Def_Formalism_LocalToGlobal_ProjectiveLattices_LatPAddRight
import Definitions.hex_ae.hex_ef.Def_Formalism_LocalToGlobal_ProjectiveLattices_FamilyUniformisationBasePointOrthogonalBis
import Definitions.hex_22.hex_b1.Def_Formalism_LocalToGlobal_ProjectiveLattices_ParCanon
import Definitions.hex_a5.hex_8d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExistsParameterConditions
import Definitions.hex_da.hex_8c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepLaws
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_a3.hex_ba.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_SubsingletonRankIndicatorIff
import Definitions.hex_3c.hex_17.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsLocalDataPrescribedPointsFlag
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PrescribedPoints
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts Formalism.MainNotions.DIV.Inh Formalism.MainNotions.DIV.Inh.LocalProvisionModel Formalism.L2.Pj NumberField

theorem GlobalTheory.PrescribedPoints.zeroLattice_subsingleton (D : D7) : Subsingleton (zeroLattice D).Y := by sorry
