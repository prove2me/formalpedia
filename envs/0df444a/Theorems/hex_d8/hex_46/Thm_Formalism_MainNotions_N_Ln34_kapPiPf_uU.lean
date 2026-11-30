-- Prove2me | Theorems.hex_d8.hex_46.Thm_Formalism_MainNotions_N_Ln34_kapPiPf_uU
-- name    : Formalism.MainNotions.N.Ln34.kapPiPf_uU
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T09:30:46.617788+00:00
-- url     : https://prove2.me/theorems/d846899e-3b94-5440-80b4-6cb439bf8f5d
-- title:
--   Ln34: kap Pi Pf u U
-- statement:
--   The Ln34 construction uses the kap Pi Pf u U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/KapPiPf.lean#L142-L215
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/KapPiPf.lean#L142-L215

import Definitions.hex_2e.hex_ab.Def_Formalism_SharpRestriction_LevelLetterCocycles_FirstFrameStepImplication
import Definitions.hex_b8.hex_3a.Def_Formalism_SharpRestriction_LevelLetterCocycles_MapCompZero
import Definitions.hex_bc.hex_6d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_SumIocPadicValNatAddFactorial
import Definitions.hex_a9.hex_29.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_KapPiPf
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
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules

theorem Formalism.MainNotions.N.Ln34.kapPiPf_uU {l : ℕ} [Fact l.Prime] (P : LocPrime l) (H : LocHW l P) (K LL : FinExt l)
    (hg : Good K 1 LL) :
    ∃ χ : ℤ_[l]ˣ, ((χ : ℤ_[l]) - 1).valuation = 1 ∧ (χ : ℤ_[l]) - 1 ≠ 0 ∧
      ∀ k : ℤ, ((((Formalism.MainNotions.DeltaInvariantLattices.uU (H.W K 1 LL hg)) ^ k : (↥(OL LL))ˣ) : ↥(OL LL))) =
        algebraMap ℤ_[l] ↥(OL LL) ((χ ^ k : ℤ_[l]ˣ) : ℤ_[l]) := by sorry
