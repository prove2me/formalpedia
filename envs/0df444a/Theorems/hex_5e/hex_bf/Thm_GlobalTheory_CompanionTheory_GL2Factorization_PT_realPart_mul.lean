-- Prove2me | Theorems.hex_5e.hex_bf.Thm_GlobalTheory_CompanionTheory_GL2Factorization_PT_realPart_mul
-- name    : GlobalTheory.CompanionTheory.GL2Factorization.PT.realPart_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:13:09.947387+00:00
-- url     : https://prove2.me/theorems/5ebfc4c2-0f6f-58bf-8424-3fa4a2074219
-- title:
--   PT: real Part mul
-- statement:
--   The PT construction uses the real Part mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FactorizationPureIntegrand.lean#L28-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FactorizationPureIntegrand.lean#L28-L36

import Mathlib
import Definitions.hex_cd.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BndIUnits
import Definitions.hex_47.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FactorizationPureIntegrand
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GL2Factorization GlobalTheory.CompanionTheory.GL2Factorization.PT

theorem GlobalTheory.CompanionTheory.GL2Factorization.PT.realPart_mul (x y : G2) : GroundTheory.Automorphic.GL2Classical.realPart (x * y) =
    GroundTheory.Automorphic.GL2Classical.realPart x * GroundTheory.Automorphic.GL2Classical.realPart y := by sorry
