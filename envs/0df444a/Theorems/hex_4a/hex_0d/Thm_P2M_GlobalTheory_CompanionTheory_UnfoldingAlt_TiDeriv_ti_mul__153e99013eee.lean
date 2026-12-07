-- Prove2me | Theorems.hex_4a.hex_0d.Thm_P2M_GlobalTheory_CompanionTheory_UnfoldingAlt_TiDeriv_ti_mul__153e99013eee
-- name    : P2M_GlobalTheory_CompanionTheory_UnfoldingAlt_TiDeriv_ti_mul__153e99013eee
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:13:36.481369+00:00
-- url     : https://prove2.me/theorems/4a0d4ac3-1f87-5672-9aee-181d70196586
-- title:
--   P2 M Global Theory Companion Theory Unfolding Alt Ti Deriv ti mul  153e99013eee: P2 M Global Theory Companion Theory Unfolding Alt Ti Deriv ti mul  153e99013eee
-- statement:
--   The P2 M Global Theory Companion Theory Unfolding Alt Ti Deriv ti mul  153e99013eee construction uses the P2 M Global Theory Companion Theory Unfolding Alt Ti Deriv ti mul  153e99013eee property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LieActionCompTransposeInv.lean#L22-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LieActionCompTransposeInv.lean#L22-L25

import Mathlib
import Definitions.hex_77.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CstD
import Definitions.hex_cf.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LieActionCompTransposeInv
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
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open Ad3.R (G2 Jd md Dt KA Set0 Coord LInv pt dia2 pri)
open GlobalTheory.CompanionTheory.UnfoldingAlt
open scoped NumberField.AdeleRing ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnfoldingAlt GlobalTheory.CompanionTheory.UnfoldingAlt.TiDeriv

theorem P2M_GlobalTheory_CompanionTheory_UnfoldingAlt_TiDeriv_ti_mul__153e99013eee (a b : G3) : ti (a * b) = ti a * ti b := by sorry

alias «GlobalTheory».«CompanionTheory».«UnfoldingAlt».«TiDeriv».«ti_mul'» := P2M_GlobalTheory_CompanionTheory_UnfoldingAlt_TiDeriv_ti_mul__153e99013eee
