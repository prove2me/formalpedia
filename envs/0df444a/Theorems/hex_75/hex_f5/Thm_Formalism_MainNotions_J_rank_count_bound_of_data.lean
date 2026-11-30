-- Prove2me | Theorems.hex_75.hex_f5.Thm_Formalism_MainNotions_J_rank_count_bound_of_data
-- name    : Formalism.MainNotions.J.rank_count_bound_of_data
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:10:28.014131+00:00
-- url     : https://prove2.me/theorems/75f5e919-6736-5322-b05a-c73b51d460db
-- title:
--   J: rank count bound of data
-- statement:
--   The J construction uses the rank count bound of data property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/DIVfromGLe.lean#L27-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/DIVfromGLe.lean#L27-L132

import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_24.hex_fe.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions Formalism.BasicNotions.DV

theorem Formalism.MainNotions.J.rank_count_bound_of_data (D : D7) (L : SizeData₂ D) (Lv : LevelData D) (C0 C : ℝ) (Δ : ℝ)
    (h4 : StandardLattice.Conclusion4f D Lv) (h5c : StandardLattice.TorusPairsWithVariant D L.sc C0 C) (h5v : StandardLattice.VandermondeVariationBound D L.sc C0 C)
    (hB : StandardLattice.DataB D L.sc C0 Δ (fun j ρ => wSz D (j + 1) ρ))
    (hR : RankHyp D) (hT : CountTie D) (hWs : Formalism.MainNotions.SizeWords L) :
    LocalQuadraticParts.HerrExtensionClause L (max C (Real.exp C)) := by sorry
