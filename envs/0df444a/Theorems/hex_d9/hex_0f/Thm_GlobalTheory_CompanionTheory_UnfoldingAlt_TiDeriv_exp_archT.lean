-- Prove2me | Theorems.hex_d9.hex_0f.Thm_GlobalTheory_CompanionTheory_UnfoldingAlt_TiDeriv_exp_archT
-- name    : GlobalTheory.CompanionTheory.UnfoldingAlt.TiDeriv.exp_archT
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:12:01.395095+00:00
-- url     : https://prove2.me/theorems/d90f18d0-7ead-5a6c-bfbd-96f417c47848
-- title:
--   Ti Deriv: exp arch T
-- statement:
--   The Ti Deriv construction uses the exp arch T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LieActionCompTransposeInv.lean#L19-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LieActionCompTransposeInv.lean#L19-L20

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

theorem GlobalTheory.CompanionTheory.UnfoldingAlt.TiDeriv.exp_archT (Y : ArchMatrix ℚ 3) : NormedSpace.exp (archT Y) = archT (NormedSpace.exp Y) := by sorry
