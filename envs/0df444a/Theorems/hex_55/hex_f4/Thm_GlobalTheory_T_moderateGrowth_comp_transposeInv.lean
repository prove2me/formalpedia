-- Prove2me | Theorems.hex_55.hex_f4.Thm_GlobalTheory_T_moderateGrowth_comp_transposeInv
-- name    : GlobalTheory.T.moderateGrowth_comp_transposeInv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:14:35.865912+00:00
-- url     : https://prove2.me/theorems/55f4f608-db96-5fa7-ae74-07eb0bd0cb70
-- title:
--   T: moderate Growth comp transpose Inv
-- statement:
--   The T construction uses the moderate Growth comp transpose Inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ModerateGrowthCompTransposeInvStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ModerateGrowthCompTransposeInvStatement.lean#L12-L13

import Mathlib
import Definitions.hex_25.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModerateGrowthCompTransposeInv
import Definitions.hex_77.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CstD
import Definitions.hex_d2.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModerateGrowthCompTransposeInvStatement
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

theorem GlobalTheory.T.moderateGrowth_comp_transposeInv : ∀ φ : G3 → ℂ, HasModerateGrowth φ → HasModerateGrowth (fun g : G3 => φ (ti g)) := by sorry
