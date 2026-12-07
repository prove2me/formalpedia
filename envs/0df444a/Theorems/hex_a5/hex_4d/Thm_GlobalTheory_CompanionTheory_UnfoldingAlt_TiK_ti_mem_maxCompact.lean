-- Prove2me | Theorems.hex_a5.hex_4d.Thm_GlobalTheory_CompanionTheory_UnfoldingAlt_TiK_ti_mem_maxCompact
-- name    : GlobalTheory.CompanionTheory.UnfoldingAlt.TiK.ti_mem_maxCompact
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:11:08.506253+00:00
-- url     : https://prove2.me/theorems/a54d82df-e9f1-5823-bce4-a274331e3fa8
-- title:
--   Ti K: ti mem max Compact
-- statement:
--   The Ti K construction uses the ti mem max Compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MaxCompactTransposeInvWeyl.lean#L121-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MaxCompactTransposeInvWeyl.lean#L121-L130

import Mathlib
import Definitions.hex_77.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CstD
import Definitions.hex_a2.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MaxCompactTransposeInvWeyl
import Theorems.hex_74.hex_aa.Thm_GroundTheory_Automorphic_Reduction_finAt_apply
import Theorems.hex_44.hex_41.Thm_GroundTheory_Automorphic_Reduction_infAt_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Reduction.finAt_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.infAt_apply


set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open Ad3.R (G2 Jd md Dt KA Set0 Coord LInv pt dia2 pri)
open GlobalTheory.CompanionTheory.UnfoldingAlt
open scoped NumberField.AdeleRing ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnfoldingAlt GlobalTheory.CompanionTheory.UnfoldingAlt.TiK
open GroundTheory.Automorphic.Reduction (archCompact euclidNorm infAt_apply finAt_apply infAt_inv finAt_inv)
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.UnfoldingAlt.TiK.ti_mem_maxCompact {k : AdelicGLn.AdelicGL ℚ n}
    (hk : k ∈ (maxCompact : Subgroup (AdelicGLn.AdelicGL ℚ n))) :
    ti k ∈ (maxCompact : Subgroup (AdelicGLn.AdelicGL ℚ n)) := by sorry
