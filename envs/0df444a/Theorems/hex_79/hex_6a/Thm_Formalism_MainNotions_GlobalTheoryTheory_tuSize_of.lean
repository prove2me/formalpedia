-- Prove2me | Theorems.hex_79.hex_6a.Thm_Formalism_MainNotions_GlobalTheoryTheory_tuSize_of
-- name    : Formalism.MainNotions.GlobalTheoryTheory.tuSize_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:06:04.423979+00:00
-- url     : https://prove2.me/theorems/796a2012-53eb-57dc-9a13-79ea5441c23f
-- title:
--   Global Theory Theory: tu Size of
-- statement:
--   The Global Theory Theory construction uses the tu Size of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/JointsL.lean#L349-L394
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/JointsL.lean#L349-L394

import Definitions.hex_e2.hex_92.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsF
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Definitions.hex_9c.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_Chosen
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_de.hex_f6.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory
open Formalism.BasicNotions Formalism.MainNotions

theorem Formalism.MainNotions.GlobalTheoryTheory.tuSize_of {eps : ℝ} (Fm : FamP eps) (C0 C x0 : ℝ)
    (h : ∀ x, x0 ≤ x → Fm.x1 < x → ∀ i : Fm.Ix x, StandardLattice.Conclusion5₂ (Fm.D x i) (Fm.L x i).sc C0 C)
    (hB : ∃ x0 : ℝ, ∀ x, x0 ≤ x → Fm.x1 < x → ∀ i : Fm.Ix x,
      ∃ (Δ : ℝ) (w : ℕ → (Fm.D x i).what₂.Tau → ℝ), StandardLattice.DataB (Fm.D x i) (Fm.L x i).sc C0 Δ w)
    (hC : C ≤ Fm.CTu) : TuSize Fm := by sorry
