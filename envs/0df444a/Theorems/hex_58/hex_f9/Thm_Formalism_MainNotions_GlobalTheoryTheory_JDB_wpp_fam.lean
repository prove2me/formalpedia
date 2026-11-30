-- Prove2me | Theorems.hex_58.hex_f9.Thm_Formalism_MainNotions_GlobalTheoryTheory_JDB_wpp_fam
-- name    : Formalism.MainNotions.GlobalTheoryTheory.JDB.wpp_fam
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:59:54.589385+00:00
-- url     : https://prove2.me/theorems/58f9a284-8a46-5851-91f1-06cf6a899997
-- title:
--   JDB: wpp fam
-- statement:
--   The JDB construction uses the wpp fam property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/FamilyPartFiveOfExplicitConstants.lean#L454-L468
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/FamilyPartFiveOfExplicitConstants.lean#L454-L468

import Definitions.hex_01.hex_c5.Def_Formalism_SharpRestriction_GlobalSchurBounds_TheoremThreeOfExplicitAndCompact
import Definitions.hex_de.hex_f6.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsL
import Definitions.hex_09.hex_67.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_FamilyPartFiveOfExplicitConstants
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
open Formalism.MainNotions.GlobalTheoryTheory.JDB
open Formalism.FrobeniusOrbits

theorem Formalism.MainNotions.GlobalTheoryTheory.JDB.wpp_fam {eps : ℝ} (Fm : FamP eps) : ∃ x0 : ℝ, ∀ x, x0 ≤ x → Fm.x1 < x → ∀ i : Fm.Ix x,
    0 < (Fm.L x i).sc.w'' (Fm.D x i).R.n ∧
    (∀ ρ j, j < (Fm.D x i).R.m → (Fm.L x i).sc.w'' (Fm.D x i).R.n ≤ wj (Fm.D x i) (j + 1) ρ) ∧
    3 / 4 * (Fm.L x i).sc.L ≤ Real.log ((Fm.L x i).sc.w'' (Fm.D x i).R.n) := by sorry
