-- Prove2me | Theorems.hex_96.hex_c6.Thm_Formalism_MainNotions_N_Ln34_LevelExpansions_ps_div
-- name    : Formalism.MainNotions.N.Ln34.LevelExpansions.ps_div
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T09:43:50.07316+00:00
-- url     : https://prove2.me/theorems/96c66b4b-167b-5004-973e-df3d28642ae0
-- title:
--   Level Expansions: ps div
-- statement:
--   The Level Expansions construction uses the ps div property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/ExpansionLowCoeffsIntegral.lean#L12-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/ExpansionLowCoeffsIntegral.lean#L12-L35

import Definitions.hex_1a.hex_25.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_PolyExpand
import Definitions.hex_76.hex_94.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_DescentValuation
import Definitions.hex_27.hex_ea.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_DvdOfCoeffSubstXPowNeZero
import Definitions.hex_d0.hex_d7.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ConstantCoeffQZeroEqP
import Definitions.hex_7e.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ExpansionLowCoeffsIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.LevelExpansions
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.DescentValuation PowerSeries

theorem Formalism.MainNotions.N.Ln34.LevelExpansions.ps_div {O : Type*} [CommRing O] [IsDomain O] (I : Ideal O) [IsAdicComplete I O] (r : O) (k : ℕ)
    (hk : 0 < k) (hr : r ^ k ∈ I) (g : PowerSeries O) :
    ∃ (o : O) (g' : PowerSeries O), g = C o + (X - C r) * g' := by sorry
