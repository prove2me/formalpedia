-- Prove2me | Theorems.hex_cb.hex_c5.Thm_GlobalTheory_CompanionTheory_UnfoldingAlt_finAt_ti
-- name    : GlobalTheory.CompanionTheory.UnfoldingAlt.finAt_ti
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:14:26.06193+00:00
-- url     : https://prove2.me/theorems/cbc519b1-9d6c-5a3f-b3e8-a0b8c79c9fc7
-- title:
--   Unfolding Alt: fin At ti
-- statement:
--   The Unfolding Alt construction uses the fin At ti property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ModerateGrowthCompTransposeInv.lean#L38-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ModerateGrowthCompTransposeInv.lean#L38-L46

import Mathlib
import Definitions.hex_77.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CstD
import Definitions.hex_25.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModerateGrowthCompTransposeInv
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnfoldingAlt

theorem GlobalTheory.CompanionTheory.UnfoldingAlt.finAt_ti {K : Type*} [Field K] [NumberField K] {n : ℕ} (v : HeightOneSpectrum (𝓞 K))
    (g : AdelicGLn.AdelicGL K n) : finAt v (ti g) = ti (finAt v g) := by sorry
