-- Prove2me | Theorems.hex_da.hex_43.Thm_P2M_CoverDenseAlt_Rename__ren_X_b6a11d2d2ef1
-- name    : P2M_CoverDenseAlt_Rename__ren_X_b6a11d2d2ef1
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:53:04.76667+00:00
-- url     : https://prove2.me/theorems/da432cb7-0772-4a8f-97ec-b988dc22ae79
-- title:
--   P2 M Cover Dense Alt Rename  ren X b6a11d2d2ef1: P2 M Cover Dense Alt Rename  ren X b6a11d2d2ef1
-- statement:
--   The P2 M Cover Dense Alt Rename  ren X b6a11d2d2ef1 construction uses the P2 M Cover Dense Alt Rename  ren X b6a11d2d2ef1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AmpleLineBundles/PtsIntegralMap.lean#L18-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AmpleLineBundles/PtsIntegralMap.lean#L18-L20

import Definitions.hex_52.hex_a5.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_HeightRecRFull
import Definitions.hex_a8.hex_2a.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_PtsIntegralMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CoverDenseAlt CoverDenseAlt.Rename₂
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights
variable {K : Type} [Fintype K] {ι ι' : K → Type} [∀ k, Fintype (ι k)] [∀ k, Fintype (ι' k)]
  (e : ∀ k, ι k ≃ ι' k)
omit [Fintype K] [∀ k, Fintype (ι k)] [∀ k, Fintype (ι' k)]

theorem P2M_CoverDenseAlt_Rename__ren_X_b6a11d2d2ef1 (k : K) (i : ι k) : ren e (X ⟨k, i⟩) = X ⟨k, e k i⟩ := by sorry

alias «CoverDenseAlt».«Rename₂».«ren_X» := P2M_CoverDenseAlt_Rename__ren_X_b6a11d2d2ef1
