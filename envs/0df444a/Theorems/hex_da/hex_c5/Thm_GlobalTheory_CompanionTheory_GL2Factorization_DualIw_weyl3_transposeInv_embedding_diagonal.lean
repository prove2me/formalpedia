-- Prove2me | Theorems.hex_da.hex_c5.Thm_GlobalTheory_CompanionTheory_GL2Factorization_DualIw_weyl3_transposeInv_embedding_diagonal
-- name    : GlobalTheory.CompanionTheory.GL2Factorization.DualIw.weyl3_transposeInv_embedding_diagonal
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:50:45.445943+00:00
-- url     : https://prove2.me/theorems/dac5513b-33e9-5a1b-a95b-d09531fa4723
-- title:
--   Dual Iw: weyl3 transpose Inv embedding diagonal
-- statement:
--   The Dual Iw construction uses the weyl3 transpose Inv embedding diagonal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/Weyl3TransposeInvEmbeddingIwasawa.lean#L85-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/Weyl3TransposeInvEmbeddingIwasawa.lean#L85-L103

import Mathlib
import Definitions.hex_69.hex_20.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_CasselmanShalikaStandardVector
import Definitions.hex_cd.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BndIUnits
import Definitions.hex_b7.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrablePowerWeightUnits
import Definitions.hex_d8.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValMeasurableEmbedding
import Definitions.hex_49.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Weyl3TransposeInvEmbeddingIwasawa
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GL2Factorization GlobalTheory.CompanionTheory.GL2Factorization.DualIw

theorem GlobalTheory.CompanionTheory.GL2Factorization.DualIw.weyl3_transposeInv_embedding_diagonal (x y : ℝˣ) :
    GL2LocalData.w3R * GL2LocalData.tinvR (GL2LocalData.emR (dg2 x y)) = dg 1 y⁻¹ x⁻¹ * GL2LocalData.w3R := by sorry
