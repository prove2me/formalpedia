-- Prove2me | Theorems.hex_5c.hex_23.Thm_PositivityTheory_PRW_SatakeDual_isUnitarisable_locRep
-- name    : PositivityTheory.PRW.SatakeDual.isUnitarisable_locRep
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-08T01:04:04.619314+00:00
-- url     : https://prove2.me/theorems/5c2385e0-8cc1-5e5c-8d0d-de8891b59908
-- title:
--   Satake Dual: is Unitarisable loc Rep
-- statement:
--   The Satake Dual construction uses the is Unitarisable loc Rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/UnitarisableLocalReps/IsUnitarisableLocRep.lean#L90-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/UnitarisableLocalReps/IsUnitarisableLocRep.lean#L90-L111

import Mathlib
import Definitions.hex_b9.hex_1b.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_GelfandKazhdanDuality_IsCuspFormDualMap
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_2e.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartStarInvT
import Definitions.hex_72.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SatakeParameterGLStarEqInvOfUnitarisable
import Definitions.hex_03.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DiscreteAutomorphicRepGLLocalComponentIsUnitaris
import Definitions.hex_12.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFiniteMeasureQuotMeasure
import Definitions.hex_e9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfMemWeakIn
import Definitions.hex_53.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfIsOpenStab
import Definitions.hex_03.hex_4d.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_UnitarisableLocalReps_IsUnitarisableLocRep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.ContraPair GlobalTheory.DiscSpec
open Formalism.UG GlobalTheory.PRep GlobalTheory.LFun GlobalTheory.UnitaryBC
open scoped GlobalTheory.CuspRep.CuspidalL2GL
open PositivityTheory PositivityTheory.PRW PositivityTheory.PRW.SatakeDual
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem PositivityTheory.PRW.SatakeDual.isUnitarisable_locRep (hB : GlobalTheory.Published.CuspFormsBoundedGL) {π : CuspSub E a} (hπ : IsNormalised π)
    (w : HeightOneSpectrum (𝓞 E)) : GlobalTheory.LGrp.IsUnitarisable (π.locRep w) := by sorry
