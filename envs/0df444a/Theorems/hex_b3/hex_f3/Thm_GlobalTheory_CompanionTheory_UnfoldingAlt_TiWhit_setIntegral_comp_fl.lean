-- Prove2me | Theorems.hex_b3.hex_f3.Thm_GlobalTheory_CompanionTheory_UnfoldingAlt_TiWhit_setIntegral_comp_fl
-- name    : GlobalTheory.CompanionTheory.UnfoldingAlt.TiWhit.setIntegral_comp_fl
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:09:38.959662+00:00
-- url     : https://prove2.me/theorems/b3f39125-0c57-599a-9b57-50c24cde2d6d
-- title:
--   Ti Whit: set Integral comp fl
-- statement:
--   The Ti Whit construction uses the set Integral comp fl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerCompTransposeInv.lean#L102-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerCompTransposeInv.lean#L102-L145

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

theorem GlobalTheory.CompanionTheory.UnfoldingAlt.TiWhit.setIntegral_comp_fl {h : (Pos 3 → 𝔸[ℚ]) → ℂ} (hc : Continuous h)
    (hp : ∀ (r : ℚ) (X : Pos 3 → 𝔸[ℚ]),
      h (fun p => if p = pb then algebraMap ℚ 𝔸[ℚ] r + X p else X p) = h X) :
    ∫ X in vecDomain ℚ (Pos 3), h (fl X) ∂vecMeasure ℚ (Pos 3) =
      ∫ X in vecDomain ℚ (Pos 3), h X ∂vecMeasure ℚ (Pos 3) := by sorry
