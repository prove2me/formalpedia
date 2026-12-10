-- Prove2me | Theorems.hex_51.hex_30.Thm_GlobalTheory_Mem_Col2_TC_AdaptedBases_ne_two_ne_q_of_adPl
-- name    : GlobalTheory.Mem.Col2.TC.AdaptedBases.ne_two_ne_q_of_adPl
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T12:46:53.921907+00:00
-- url     : https://prove2.me/theorems/5130ad58-71a0-5a70-98b8-be7ac8c23a0d
-- title:
--   Adapted Bases: ne two ne q of ad Pl
-- statement:
--   The Adapted Bases construction uses the ne two ne q of ad Pl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NormNatCastEqOne.lean#L140-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NormNatCastEqOne.lean#L140-L148

import Mathlib
import Definitions.hex_93.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedVectorEqOfStandardData
import Definitions.hex_78.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsTwIffCanonEq
import Definitions.hex_42.hex_1c.Def_Formalism_LocalToGlobal_KernelLattices_TopPin
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_23.hex_95.Def_Formalism_LocalToGlobal_KernelLattices_InterlaceAll
import Definitions.hex_a6.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_JetsInIffStepField
import Definitions.hex_fa.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnramifiedOfIsCMUnram
import Definitions.hex_65.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FiniteNotIsUnitOneAddSmul
import Definitions.hex_a0.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormPadicEmbeddingLeOneOfMemInverseHalfDifferent
import Definitions.hex_19.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsRBasisOfLocBasis
import Definitions.hex_6d.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormNatCastEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Classical
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.TC.AdaptedBases
variable {D : D7}

theorem GlobalTheory.Mem.Col2.TC.AdaptedBases.ne_two_ne_q_of_adPl {w : D.what₂.places.Pl} (hw : AdPl D w) :
    D.what₂.places.resChar w ∉ D.host.small ∧ D.what₂.places.resChar w ≠ D.host.q := by sorry
