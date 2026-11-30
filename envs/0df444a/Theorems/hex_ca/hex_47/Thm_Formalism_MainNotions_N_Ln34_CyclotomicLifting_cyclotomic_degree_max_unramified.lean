-- Prove2me | Theorems.hex_ca.hex_47.Thm_Formalism_MainNotions_N_Ln34_CyclotomicLifting_cyclotomic_degree_max_unramified
-- name    : Formalism.MainNotions.N.Ln34.CyclotomicLifting.cyclotomic_degree_max_unramified
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:48:21.8799+00:00
-- url     : https://prove2.me/theorems/ca47259c-c26f-5232-b6e4-d8ff78844230
-- title:
--   Cyclotomic Lifting: cyclotomic degree max unramified
-- statement:
--   The Cyclotomic Lifting construction uses the cyclotomic degree max unramified property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/LiftPfA.lean#L46-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/LiftPfA.lean#L46-L51

import Definitions.hex_3d.hex_b4.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalFormOfThreeInputs
import Definitions.hex_dd.hex_13.Def_Formalism_SharpRestriction_LevelLetterCocycles_FinrankMaxUnramifiedSubfieldPadicFinExtPos
import Definitions.hex_ce.hex_87.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_LiftPfA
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

theorem Formalism.MainNotions.N.Ln34.CyclotomicLifting.cyclotomic_degree_max_unramified (K : FinExt l) : (K0 K).relfinrank (Ks K 1) = l - 1 := by sorry
