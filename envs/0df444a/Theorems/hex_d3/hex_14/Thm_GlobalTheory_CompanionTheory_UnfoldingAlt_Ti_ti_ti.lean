-- Prove2me | Theorems.hex_d3.hex_14.Thm_GlobalTheory_CompanionTheory_UnfoldingAlt_Ti_ti_ti
-- name    : GlobalTheory.CompanionTheory.UnfoldingAlt.Ti.ti_ti
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:10:05.764988+00:00
-- url     : https://prove2.me/theorems/d314ca67-7304-5615-add5-298ce28d1296
-- title:
--   Ti: ti ti
-- statement:
--   The Ti construction uses the ti ti property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TransposeInvProperties.lean#L19-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TransposeInvProperties.lean#L19-L21

import Mathlib
import Definitions.hex_77.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CstD
import Definitions.hex_1d.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TransposeInvProperties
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnfoldingAlt GlobalTheory.CompanionTheory.UnfoldingAlt.Ti

theorem GlobalTheory.CompanionTheory.UnfoldingAlt.Ti.ti_ti {R : Type} [CommRing R] {n : ℕ} (g : GL (Fin n) R) : ti (ti g) = g := by sorry
