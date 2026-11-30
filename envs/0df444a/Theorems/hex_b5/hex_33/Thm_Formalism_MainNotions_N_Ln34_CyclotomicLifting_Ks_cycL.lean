-- Prove2me | Theorems.hex_b5.hex_33.Thm_Formalism_MainNotions_N_Ln34_CyclotomicLifting_Ks_cycL
-- name    : Formalism.MainNotions.N.Ln34.CyclotomicLifting.Ks_cycL
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:48:23.536056+00:00
-- url     : https://prove2.me/theorems/b533f2ec-bc61-5909-bac5-5bf0445d7c82
-- title:
--   Cyclotomic Lifting: Ks cyc L
-- statement:
--   The Cyclotomic Lifting construction uses the Ks cyc L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/LiftPfA.lean#L41-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/LiftPfA.lean#L41-L44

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

theorem Formalism.MainNotions.N.Ln34.CyclotomicLifting.Ks_cycL (K : FinExt l) : Ks (cycL K) 1 = Ks K 1 := by sorry
