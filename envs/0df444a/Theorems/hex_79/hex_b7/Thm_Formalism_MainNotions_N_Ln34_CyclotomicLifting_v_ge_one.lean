-- Prove2me | Theorems.hex_79.hex_b7.Thm_Formalism_MainNotions_N_Ln34_CyclotomicLifting_v_ge_one
-- name    : Formalism.MainNotions.N.Ln34.CyclotomicLifting.v_ge_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:30:15.652134+00:00
-- url     : https://prove2.me/theorems/79b7b681-0205-5172-80be-aff5d1f08edc
-- title:
--   Cyclotomic Lifting: v ge one
-- statement:
--   The Cyclotomic Lifting construction uses the v ge one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/LiftPfB.lean#L96-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/LiftPfB.lean#L96-L109

import Definitions.hex_ce.hex_87.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_LiftPfA
import Definitions.hex_3f.hex_ab.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_LiftPfB
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.CyclotomicLifting
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module
variable {l : ℕ} [Fact l.Prime]

theorem Formalism.MainNotions.N.Ln34.CyclotomicLifting.v_ge_one (P : LocPrime l) (LL : FinExt l) (x : ℚ_[l]) (hx : ‖x‖ ≤ (l : ℝ)⁻¹) :
    (1 : WithTop ℚ) ≤ P.v LL (algebraMap ℚ_[l] ↥LL.1 x) := by sorry
