-- Prove2me | Theorems.hex_72.hex_76.Thm_GlobalTheory_CompanionTheory_UnfoldingAlt_TiWhit_setIntegral_comp_sw
-- name    : GlobalTheory.CompanionTheory.UnfoldingAlt.TiWhit.setIntegral_comp_sw
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:08:59.733693+00:00
-- url     : https://prove2.me/theorems/7276a6f5-1e68-536b-90b0-2072c927e89f
-- title:
--   Ti Whit: set Integral comp sw
-- statement:
--   The Ti Whit construction uses the set Integral comp sw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerCompTransposeInv.lean#L78-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerCompTransposeInv.lean#L78-L100

import Mathlib
import Definitions.hex_77.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CstD
import Definitions.hex_47.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerCompTransposeInv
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
open scoped NumberField.AdeleRing ENNReal Pointwise
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnfoldingAlt GlobalTheory.CompanionTheory.UnfoldingAlt.TiWhit
open GroundTheory.Automorphic.FourierWhittaker

theorem GlobalTheory.CompanionTheory.UnfoldingAlt.TiWhit.setIntegral_comp_sw (h : (Pos 3 → 𝔸[ℚ]) → ℂ) :
    ∫ X in vecDomain ℚ (Pos 3), h (fun p => X (sw p)) ∂vecMeasure ℚ (Pos 3) =
      ∫ X in vecDomain ℚ (Pos 3), h X ∂vecMeasure ℚ (Pos 3) := by sorry
