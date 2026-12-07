-- Prove2me | Theorems.hex_9d.hex_15.Thm_GlobalTheory_CompanionTheory_GL2Factorization_PT_eR_eq
-- name    : GlobalTheory.CompanionTheory.GL2Factorization.PT.eR_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:12:53.261219+00:00
-- url     : https://prove2.me/theorems/9d15e7cd-6168-5cfe-b35b-b2a2b84c64b3
-- title:
--   PT: e R eq
-- statement:
--   The PT construction uses the e R eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FactorizationPureIntegrand.lean#L38-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FactorizationPureIntegrand.lean#L38-L46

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

theorem GlobalTheory.CompanionTheory.GL2Factorization.PT.eR_eq (x : InfiniteAdeleRing ℚ) : GP.eR (x GP.wR) = RationalIdeles.realEquiv x := by sorry
