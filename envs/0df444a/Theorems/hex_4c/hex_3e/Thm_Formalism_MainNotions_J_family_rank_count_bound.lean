-- Prove2me | Theorems.hex_4c.hex_3e.Thm_Formalism_MainNotions_J_family_rank_count_bound
-- name    : Formalism.MainNotions.J.family_rank_count_bound
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:09:01.952141+00:00
-- url     : https://prove2.me/theorems/4c3e1fc2-c882-502a-a1e7-844240b3c999
-- title:
--   J: family rank count bound
-- statement:
--   The J construction uses the family rank count bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/DIVfromGLe.lean#L134-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/DIVfromGLe.lean#L134-L152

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

theorem Formalism.MainNotions.J.family_rank_count_bound {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (C0 : ℝ)
    (h4 : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), StandardLattice.Conclusion4f (Fm.D x i) (Fm.ex x hx i).lev)
    (h5 : StandardLattice.PartFiveFamilyBounds Fm)
    (hE : ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, Formalism.MainNotions.SizeWords (Fm.L x i) ∧ RankHyp (Fm.D x i) ∧
      ∃ Δ : ℝ, StandardLattice.DataB (Fm.D x i) (Fm.L x i).sc C0 Δ (fun j ρ => wSz (Fm.D x i) (j + 1) ρ)) :
    LocalQuadraticParts.CountFamily Fm := by sorry
