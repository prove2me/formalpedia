-- Prove2me | Theorems.hex_5e.hex_51.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FrameNormRestrictedDensity_RestrDensity_genSup_pos
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.FrameNormRestrictedDensity.RestrDensity.genSup_pos
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:41:30.469157+00:00
-- url     : https://prove2.me/theorems/5e5174cb-a311-5f98-9f42-480e6825bab3
-- title:
--   Restr Density: gen Sup pos
-- statement:
--   The Restr Density construction uses the gen Sup pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/HeightDefect/FrameNormRestrictedDensity.lean#L70-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/HeightDefect/FrameNormRestrictedDensity.lean#L70-L78

import Mathlib
import Definitions.hex_32.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompHt
import Definitions.hex_cc.hex_42.Def_Formalism_LocalToGlobal_ProjectiveLattices_XcLat
import Definitions.hex_a6.hex_03.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightedPrimeSumBound
import Definitions.hex_a3.hex_31.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_FrameNormRestrictedDensity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.FrameNormRestrictedDensity
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {D : D7} {T : Core D}

theorem GlobalTheory.IndefiniteRowSideFullHecke.FrameNormRestrictedDensity.RestrDensity.genSup_pos {h : LawsCore T} {j : ℕ} {hG : GenFrEx (T.Q.Xo j) T.Q.c} {fn : FrameNorms T j}
    {yP : GenericFrames T j} {ka : WeightFamilies.Wt D j} (H : RestrDensity h j hG fn yP ka) (F : (recB h).Cusp j ka)
    (hF : F ∈ (recB h).Mlat j ka) (Z : Comp (T.Q.Xo j) T.Q.c) (hZ : evC hG Z F.1 ≠ 0) (σ : T.Q.c.F →+* ℂ) :
    0 < genSup hG fn yP ka F.1 Z σ := by sorry
