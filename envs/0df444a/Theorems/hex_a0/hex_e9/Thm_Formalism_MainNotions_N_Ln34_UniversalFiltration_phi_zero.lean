-- Prove2me | Theorems.hex_a0.hex_e9.Thm_Formalism_MainNotions_N_Ln34_UniversalFiltration_phi_zero
-- name    : Formalism.MainNotions.N.Ln34.UniversalFiltration.phi_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:36:53.608735+00:00
-- url     : https://prove2.me/theorems/a0e9b3b8-77b6-5e4d-a29e-7552d2ffbe8a
-- title:
--   Universal Filtration: phi zero
-- statement:
--   The Universal Filtration construction uses the phi zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/UniversalFiltrationHolds.lean#L131-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/UniversalFiltrationHolds.lean#L131-L146

import Definitions.hex_8e.hex_7e.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_LatticeFinrank
import Definitions.hex_7f.hex_a6.Def_Formalism_SharpRestriction_LevelLetterCocycles_DdRFull
import Definitions.hex_c0.hex_2f.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_UniversalFiltrationHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option synthInstance.maxHeartbeats 400000
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.UniversalFiltration
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.N.Ln34 Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules PowerSeries
open scoped TensorProduct

theorem Formalism.MainNotions.N.Ln34.UniversalFiltration.phi_zero (D : D7) (HW : HWOf D.loc) {l : ℕ} [Fact l.Prime] (hl : l ≠ 2) (K LL : FinExt l) (hG : Good K 1 LL)
    (π' : LetA ↥(OL LL) (finrank ℚ_[l] ↥(K0 K))) (E : ZMod (finrank ℚ_[l] ↥(K0 K)) → Polynomial ↥(OL LL))
    (hp9 : Formalism.MainNotions.DeltaInvariantLattices.wachRingRelations ((HW l).W K 1 LL hG) (eK K) (sK l K) π' E) (c : ZMod (finrank ℚ_[l] ↥(K0 K))) (ζ : ↥LL.1)
    (hζ : ζ ^ ((D.loc l).PD K).p = 1 ∧ ζ ≠ 1) : PowerSeries.constantCoeff (((HW l).W K 1 LL hG).lev c ζ (((HW l).W K 1 LL hG).φA π')) = 0 := by sorry
