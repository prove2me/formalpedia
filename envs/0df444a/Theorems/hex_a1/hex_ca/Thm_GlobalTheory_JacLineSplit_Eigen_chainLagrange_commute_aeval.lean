-- Prove2me | Theorems.hex_a1.hex_ca.Thm_GlobalTheory_JacLineSplit_Eigen_chainLagrange_commute_aeval
-- name    : GlobalTheory.JacLineSplit.Eigen.chainLagrange_commute_aeval
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:13:09.125516+00:00
-- url     : https://prove2.me/theorems/a1ca183c-54df-598c-9503-e16e64cb4c57
-- title:
--   Eigen: chain Lagrange commute aeval
-- statement:
--   The Eigen construction uses the chain Lagrange commute aeval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/LineCellScalars.lean#L18-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/LineCellScalars.lean#L18-L25

import Mathlib
import Definitions.hex_b1.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinePlace
import Definitions.hex_16.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellFunctorOfCharCentral
import Definitions.hex_37.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SizeMatrixCharacterLeviBlockExists
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_ee.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CentralExponentBoundOver
import Definitions.hex_5a.hex_91.Def_Development_AutomorphicArithmetic_LocalEmbeddings_LineCellScalars
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.LeviBlockExponent GlobalTheory.CuspBlock GlobalTheory.JacLineSplit
noncomputable section
open GlobalTheory GlobalTheory.JacLineSplit GlobalTheory.JacLineSplit.Eigen
open Polynomial

theorem GlobalTheory.JacLineSplit.Eigen.chainLagrange_commute_aeval {V : Type} [AddCommGroup V] [Module ℂ V]
    {B T : Module.End ℂ V} (h : Commute B T) (p : ℂ[X]) : Commute B (aeval T p) := by sorry
