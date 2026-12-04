-- Prove2me | Theorems.hex_6e.hex_78.Thm_GlobalTheory_CompanionTheory_ContraProd_contra_rep_isIrreducible
-- name    : GlobalTheory.CompanionTheory.ContraProd.contra_rep_isIrreducible
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T17:34:17.847864+00:00
-- url     : https://prove2.me/theorems/6e784a18-6fdf-52fc-af2b-34a609746d9c
-- title:
--   Contra Prod: contra rep is Irreducible
-- statement:
--   The Contra Prod construction uses the contra rep is Irreducible property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContragredientProductIrreducible.lean#L158-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContragredientProductIrreducible.lean#L158-L161

import Mathlib
import Definitions.hex_9f.hex_02.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_LSegJacquet
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_2d.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ParabolicInductionContragredient
import Definitions.hex_fe.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SmoothContragredientIrreducibleAndReflexive
import Definitions.hex_4e.hex_42.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaCorrespondenceLargeRank
import Definitions.hex_62.hex_25.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ParabolicInductionTensorProductHasFiniteLength
import Definitions.hex_e5.hex_07.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PairingEquivContra
import Definitions.hex_a5.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormalisedInductionProductParabolicPiTensor
import Definitions.hex_4a.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContraAdmissibleTrace
import Definitions.hex_96.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SchurAdmissibleAlt
import Definitions.hex_7d.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContragredientProductIrreducible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ContraProd
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.CompanionTheory.ContraProd.contra_rep_isIrreducible (hA : GlobalTheory.Published.IrreducibleAdmissibleGL) (x : IrrGL k) :
    (contra x.rep).IsIrreducible := by sorry
