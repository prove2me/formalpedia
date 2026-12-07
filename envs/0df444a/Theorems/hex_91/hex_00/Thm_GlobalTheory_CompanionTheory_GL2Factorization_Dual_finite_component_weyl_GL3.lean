-- Prove2me | Theorems.hex_91.hex_00.Thm_GlobalTheory_CompanionTheory_GL2Factorization_Dual_finite_component_weyl_GL3
-- name    : GlobalTheory.CompanionTheory.GL2Factorization.Dual.finite_component_weyl_GL3
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:13:01.980752+00:00
-- url     : https://prove2.me/theorems/91004663-e7ec-5914-b054-c6be19af8576
-- title:
--   Dual: finite component weyl GL3
-- statement:
--   The Dual construction uses the finite component weyl GL3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DualProductWhittakerFactor.lean#L25-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DualProductWhittakerFactor.lean#L25-L27

import Mathlib
import Definitions.hex_cd.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BndIUnits
import Definitions.hex_40.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DualProductWhittakerFactor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open GroundTheory.Global.AdicLiesOver
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open Ad3.R (G2 Jd md KA lc)
open scoped NumberField.AdeleRing ValuativeRel
open GlobalTheory.CompanionTheory.GL2Factorization
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GL2Factorization GlobalTheory.CompanionTheory.GL2Factorization.Dual

theorem GlobalTheory.CompanionTheory.GL2Factorization.Dual.finite_component_weyl_GL3 (v : Pl) : finAt v (w3 : G3) = GL2LocalData.w3 := by sorry
