-- Prove2me | Theorems.hex_49.hex_65.Thm_Formalism_MainNotions_N_Ln34_CyclotomicLifting_GKin_normal
-- name    : Formalism.MainNotions.N.Ln34.CyclotomicLifting.GKin_normal
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:38:49.458749+00:00
-- url     : https://prove2.me/theorems/496523b9-3754-4d2c-b43d-e3907f6f60d3
-- title:
--   Cyclotomic Lifting: GKin normal
-- statement:
--   The Cyclotomic Lifting construction uses the GKin normal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/LiftPfB.lean#L38-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/LiftPfB.lean#L38-L46

import Definitions.hex_ce.hex_87.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_LiftPfA
import Definitions.hex_3f.hex_ab.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_LiftPfB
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

theorem Formalism.MainNotions.N.Ln34.CyclotomicLifting.GKin_normal (K : FinExt l) (hKK : K.1 ≤ (cycL K).1) : (GKin hKK).Normal := by sorry
