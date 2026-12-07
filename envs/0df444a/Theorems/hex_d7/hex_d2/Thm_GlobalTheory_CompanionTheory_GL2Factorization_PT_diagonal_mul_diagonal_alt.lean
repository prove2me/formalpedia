-- Prove2me | Theorems.hex_d7.hex_d2.Thm_GlobalTheory_CompanionTheory_GL2Factorization_PT_diagonal_mul_diagonal_alt
-- name    : GlobalTheory.CompanionTheory.GL2Factorization.PT.diagonal_mul_diagonal_alt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:13:04.837824+00:00
-- url     : https://prove2.me/theorems/d7d23def-8a98-5f85-b97d-55d508ac788d
-- title:
--   PT: diagonal mul diagonal alt
-- statement:
--   The PT construction uses the diagonal mul diagonal alt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FactorizationPureIntegrand.lean#L22-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FactorizationPureIntegrand.lean#L22-L25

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
variable {R : Type*} [CommRing R]

theorem GlobalTheory.CompanionTheory.GL2Factorization.PT.diagonal_mul_diagonal_alt (a b c d : Rˣ) : (dg2 a b : GL (Fin 2) R) * dg2 c d = dg2 (a * c) (b * d) := by sorry
