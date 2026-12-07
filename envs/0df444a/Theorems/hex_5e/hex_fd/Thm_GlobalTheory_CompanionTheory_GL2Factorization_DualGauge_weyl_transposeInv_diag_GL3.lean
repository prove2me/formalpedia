-- Prove2me | Theorems.hex_5e.hex_fd.Thm_GlobalTheory_CompanionTheory_GL2Factorization_DualGauge_weyl_transposeInv_diag_GL3
-- name    : GlobalTheory.CompanionTheory.GL2Factorization.DualGauge.weyl_transposeInv_diag_GL3
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:13:16.460492+00:00
-- url     : https://prove2.me/theorems/5efd0052-edd7-5fd0-b7f0-ca5327d968a2
-- title:
--   Dual Gauge: weyl transpose Inv diag GL3
-- statement:
--   The Dual Gauge construction uses the weyl transpose Inv diag GL3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteGrowthDualWhittaker.lean#L30-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteGrowthDualWhittaker.lean#L30-L37

import Mathlib
import Definitions.hex_cd.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BndIUnits
import Definitions.hex_75.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteGrowthDualWhittaker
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GL2Factorization GlobalTheory.CompanionTheory.GL2Factorization.DualGauge
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.GL2Factorization.DualGauge.weyl_transposeInv_diag_GL3 (x y z : Fˣ) :
    (GL2LocalData.w3 : GL (Fin 3) F) * GL2LocalData.tinv (dg x y z) = dg z⁻¹ y⁻¹ x⁻¹ * GL2LocalData.w3 := by sorry
