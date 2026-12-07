-- Prove2me | Theorems.hex_8b.hex_ff.Thm_GlobalTheory_CompanionTheory_UnfoldingAlt_TiDeriv_eL_smul
-- name    : GlobalTheory.CompanionTheory.UnfoldingAlt.TiDeriv.eL_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:13:01.703046+00:00
-- url     : https://prove2.me/theorems/8bffdb04-5979-59a7-a589-07b666c52a0b
-- title:
--   Ti Deriv: e L smul
-- statement:
--   The Ti Deriv construction uses the e L smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LieActionCompTransposeInv.lean#L69-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LieActionCompTransposeInv.lean#L69-L73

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

theorem GlobalTheory.CompanionTheory.UnfoldingAlt.TiDeriv.eL_smul (i j : Fin 3) (t : ℝ) :
    (((-t) • eL j i : archLie ℚ 3) : ArchMatrix ℚ 3) = archT (-((t • eL i j : archLie ℚ 3) : ArchMatrix ℚ 3)) := by sorry
