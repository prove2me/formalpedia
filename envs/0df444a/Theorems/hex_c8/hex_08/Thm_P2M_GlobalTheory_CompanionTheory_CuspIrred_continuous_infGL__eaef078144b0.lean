-- Prove2me | Theorems.hex_c8.hex_08.Thm_P2M_GlobalTheory_CompanionTheory_CuspIrred_continuous_infGL__eaef078144b0
-- name    : P2M_GlobalTheory_CompanionTheory_CuspIrred_continuous_infGL__eaef078144b0
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:50:48.213175+00:00
-- url     : https://prove2.me/theorems/c8086111-1bb6-528c-aacb-67443504b849
-- title:
--   P2 M Global Theory Companion Theory Cusp Irred continuous inf GL  eaef078144b0: P2 M Global Theory Companion Theory Cusp Irred continuous inf GL  eaef078144b0
-- statement:
--   The P2 M Global Theory Companion Theory Cusp Irred continuous inf GL  eaef078144b0 construction uses the P2 M Global Theory Companion Theory Cusp Irred continuous inf GL  eaef078144b0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IrreducibleSmoothModuleUnique.lean#L19-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IrreducibleSmoothModuleUnique.lean#L19-L21

import Mathlib
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_cd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__NotIsFinitePartOfBot_411f8648bdf7f9f3
import Definitions.hex_1e.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AnalyticOrthogonalVanishingStatement
import Definitions.hex_90.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_L2InnerDerivativeTranslateStatement
import Definitions.hex_9f.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubgroupOneParameterClosedEqTopStatement
import Definitions.hex_89.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IrreducibleCuspidalFormL2MemStatement
import Definitions.hex_63.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LiePowerL2FactorialBoundStatement
import Definitions.hex_ef.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IrreducibleSmoothModuleUnique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Topology Matrix GlobalTheory.AutomorphicL2Unitary GlobalTheory.DiscreteSum GlobalTheory.OpTrace GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CuspIrred
open scoped InnerProductSpace
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
  {μ : Measure (GA E a)} [μ.IsHaarMeasure] [μ.IsMulRightInvariant]

theorem P2M_GlobalTheory_CompanionTheory_CuspIrred_continuous_infGL__eaef078144b0 : Continuous (infGL E a) := by sorry

alias «GlobalTheory».«CompanionTheory».«CuspIrred».«continuous_infGL'» := P2M_GlobalTheory_CompanionTheory_CuspIrred_continuous_infGL__eaef078144b0
