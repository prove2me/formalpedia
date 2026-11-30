-- Prove2me | Theorems.hex_d4.hex_21.Thm_Formalism_MainNotions_N_Ln34_GenPf_isFractionRing
-- name    : Formalism.MainNotions.N.Ln34.GenPf.isFractionRing
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T11:40:14.414727+00:00
-- url     : https://prove2.me/theorems/d4212a5a-bedd-5713-a4f0-dd20332fc041
-- title:
--   Gen Pf: is Fraction Ring
-- statement:
--   The Gen Pf construction uses the is Fraction Ring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/GeneratorBoundOfHypotheses.lean#L91-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/GeneratorBoundOfHypotheses.lean#L91-L94

import Definitions.hex_3d.hex_b4.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalFormOfThreeInputs
import Definitions.hex_a3.hex_f5.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_GeneratorBoundOfHypotheses
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.GenPf
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules
variable {l : ℕ} [Fact l.Prime]

theorem Formalism.MainNotions.N.Ln34.GenPf.isFractionRing (LL : FinExt l) : IsFractionRing ↥(OL LL) ↥LL.1 := by sorry
