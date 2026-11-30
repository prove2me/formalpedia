-- Prove2me | Theorems.hex_c1.hex_29.Thm_P2M_CoverDenseAlt_Rename__comap_C_c3bfde6a67f4
-- name    : P2M_CoverDenseAlt_Rename__comap_C_c3bfde6a67f4
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:50:45.017847+00:00
-- url     : https://prove2.me/theorems/c1291644-4633-445c-ac1f-6566d739ecf4
-- title:
--   P2 M Cover Dense Alt Rename  comap C c3bfde6a67f4: P2 M Cover Dense Alt Rename  comap C c3bfde6a67f4
-- statement:
--   The P2 M Cover Dense Alt Rename  comap C c3bfde6a67f4 construction uses the P2 M Cover Dense Alt Rename  comap C c3bfde6a67f4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AmpleLineBundles/PtsIntegralMap.lean#L46-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AmpleLineBundles/PtsIntegralMap.lean#L46-L49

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

theorem P2M_CoverDenseAlt_Rename__comap_C_c3bfde6a67f4 (V : Ideal (MRing ι)) :
    (V.map (ren e)).comap (C : ℤ →+* MRing ι') = V.comap (C : ℤ →+* MRing ι) := by sorry

alias «CoverDenseAlt».«Rename₂».«comap_C» := P2M_CoverDenseAlt_Rename__comap_C_c3bfde6a67f4
