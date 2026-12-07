-- Prove2me | Theorems.hex_75.hex_7c.Thm_GlobalTheory_T_cuspidal_comp_transposeInv
-- name    : GlobalTheory.T.cuspidal_comp_transposeInv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:10:09.987501+00:00
-- url     : https://prove2.me/theorems/757c020d-8ef9-57a4-b91a-7f64e71a075d
-- title:
--   T: cuspidal comp transpose Inv
-- statement:
--   The T construction uses the cuspidal comp transpose Inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CuspidalCompTransposeInvStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CuspidalCompTransposeInvStatement.lean#L12-L13

import Mathlib
import Definitions.hex_ed.hex_08.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalCompTransposeInv
import Definitions.hex_77.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CstD
import Definitions.hex_22.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalCompTransposeInvStatement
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
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open Ad3.R (G2 Jd md Dt KA Set0 Coord LInv pt dia2 pri)
open GlobalTheory.CompanionTheory.UnfoldingAlt
open scoped NumberField.AdeleRing ENNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.cuspidal_comp_transposeInv : ∀ φ : G3 → ℂ, IsLeftInvariant φ → IsCuspidal φ → IsCuspidal (fun g : G3 => φ (ti g)) := by sorry
