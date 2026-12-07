-- Prove2me | Theorems.hex_58.hex_a0.Thm_GlobalTheory_CompanionTheory_GL2Factorization_Dual_finAt_ti
-- name    : GlobalTheory.CompanionTheory.GL2Factorization.Dual.finAt_ti
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:12:58.576337+00:00
-- url     : https://prove2.me/theorems/58a072fa-0836-5ef2-9c2c-76daab884037
-- title:
--   Dual: fin At ti
-- statement:
--   The Dual construction uses the fin At ti property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DualProductWhittakerFactor.lean#L19-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DualProductWhittakerFactor.lean#L19-L23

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

theorem GlobalTheory.CompanionTheory.GL2Factorization.Dual.finAt_ti {n : ℕ} (v : Pl) (g : GL (Fin n) 𝔸[ℚ]) :
    finAt v (ti g) = GL2LocalData.tinv (finAt v g) := by sorry
