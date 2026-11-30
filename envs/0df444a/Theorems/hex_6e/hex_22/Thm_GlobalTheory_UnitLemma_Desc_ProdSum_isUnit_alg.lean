-- Prove2me | Theorems.hex_6e.hex_22.Thm_GlobalTheory_UnitLemma_Desc_ProdSum_isUnit_alg
-- name    : GlobalTheory.UnitLemma.Desc.ProdSum.isUnit_alg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:15:56.891555+00:00
-- url     : https://prove2.me/theorems/6e22aef2-7117-5906-82a7-4dad1fb08acc
-- title:
--   Prod Sum: is Unit alg
-- statement:
--   The Prod Sum construction uses the is Unit alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TendstoSignedLatticeSumProductSubFactors.lean#L25-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TendstoSignedLatticeSumProductSubFactors.lean#L25-L29

import Mathlib
import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
import Definitions.hex_05.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LinearDescent
import Definitions.hex_bc.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DltEqZero
import Definitions.hex_be.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlternatingDifferenceTermWindowStatement
import Definitions.hex_d8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TendstoBadWindowDivRhoStatement
import Definitions.hex_3c.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumStableLatticesProductEqQPowMulStatement
import Definitions.hex_ef.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteStableLatticesDifferenceTermNeZeroStatement
import Definitions.hex_7a.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUniformizerIdempotentFrameProdStatement
import Definitions.hex_f8.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RhoProdFiniteAlgebraWithInvolutionStatement
import Definitions.hex_a0.hex_99.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLatticeIdempotentPositionInvolutionStableStatement
import Definitions.hex_b4.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SgnLatProdEqEtaResultantMulStatement
import Definitions.hex_ce.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ProductLatticePositionsAndTermsStatement
import Definitions.hex_a9.hex_72.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TendstoSignedLatticeSumProductSubFactors
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UnitLemma GlobalTheory.UnitLemma.Desc GlobalTheory.UnitLemma.Desc.ProdSum
open GlobalTheory.UnitLemma GlobalTheory.UnitLemma.Desc Polynomial Filter Topology

theorem GlobalTheory.UnitLemma.Desc.ProdSum.isUnit_alg {K : UQ} (B : InvAlg K) {a : K.O} (ha : a ≠ 0) : IsUnit (algebraMap K.O B.A a) := by sorry
