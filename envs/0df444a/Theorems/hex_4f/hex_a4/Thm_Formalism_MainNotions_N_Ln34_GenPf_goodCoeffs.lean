-- Prove2me | Theorems.hex_4f.hex_a4.Thm_Formalism_MainNotions_N_Ln34_GenPf_goodCoeffs
-- name    : Formalism.MainNotions.N.Ln34.GenPf.goodCoeffs
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:29:53.088147+00:00
-- url     : https://prove2.me/theorems/4fa4a545-3871-5327-8f28-1ef7de575a68
-- title:
--   Gen Pf: good Coeffs
-- statement:
--   The Gen Pf construction uses the good Coeffs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/GeneratorBoundOfHypotheses.lean#L125-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/GeneratorBoundOfHypotheses.lean#L125-L129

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

theorem Formalism.MainNotions.N.Ln34.GenPf.goodCoeffs (P : LocPrime l) (K LL : FinExt l) (hg : Good K 1 LL)
    (T : LocLat ↥(GK K) ℚ_[l] ↥LL.1 ↥(OL LL)) [Fintype (↥K.1 →ₐ[ℚ_[l]] ↥LL.1)] :
    GoodCoeffs (K := ↥K.1) (Qp := ℚ_[l]) (LL := ↥LL.1) (O := ↥(OL LL)) (V := T.V) := by sorry
