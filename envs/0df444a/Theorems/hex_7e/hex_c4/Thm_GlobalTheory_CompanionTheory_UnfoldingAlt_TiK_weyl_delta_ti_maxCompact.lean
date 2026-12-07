-- Prove2me | Theorems.hex_7e.hex_c4.Thm_GlobalTheory_CompanionTheory_UnfoldingAlt_TiK_weyl_delta_ti_maxCompact
-- name    : GlobalTheory.CompanionTheory.UnfoldingAlt.TiK.weyl_delta_ti_maxCompact
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:10:44.006557+00:00
-- url     : https://prove2.me/theorems/7ec4d92f-f274-5f13-ac2e-741764685776
-- title:
--   Ti K: weyl delta ti max Compact
-- statement:
--   The Ti K construction uses the weyl delta ti max Compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MaxCompactTransposeInvWeyl.lean#L199-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MaxCompactTransposeInvWeyl.lean#L199-L205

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

theorem GlobalTheory.CompanionTheory.UnfoldingAlt.TiK.weyl_delta_ti_maxCompact : (w3 : G3) ∈ (maxCompact : Subgroup G3) ∧ dia dl3 ∈ (maxCompact : Subgroup G3) ∧
    (w2 : G2) ∈ (maxCompact : Subgroup G2) ∧ dia2 dl2 ∈ (maxCompact : Subgroup G2) ∧
    (∀ k ∈ (maxCompact : Subgroup G3), ti k ∈ (maxCompact : Subgroup G3)) ∧
    (∀ k ∈ (maxCompact : Subgroup G2), ti k ∈ (maxCompact : Subgroup G2)) ∧
    (w3 : G3) = dia w3 ∧ (w2 : G2) = dia2 w2 := by sorry
