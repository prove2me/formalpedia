-- Prove2me | Theorems.hex_54.hex_2e.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_EigB_XLam_le_loc
-- name    : PI.UnitaryGroupMassFormula.BetaLUniq.EigB.XLam_le_loc
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T21:12:38.144263+00:00
-- url     : https://prove2.me/theorems/542ecff3-bee6-52e7-af31-81d0d4df0828
-- title:
--   Eig B: XLam le loc
-- statement:
--   The Eig B construction uses the XLam le loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BetaUniqueness/FlagVectorMemLocalization.lean#L159-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BetaUniqueness/FlagVectorMemLocalization.lean#L159-L170

import Mathlib
import Definitions.hex_49.hex_58.Def_Formalism_PeriodIntegrals_BetaLUniq
import Definitions.hex_fd.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Lemmas
import Definitions.hex_18.hex_98.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_EqZeroOfNormLtOne
import Definitions.hex_6f.hex_4f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_FlagVectorMemLocalization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat IsDedekindDomain
open PI.UnitaryGroupMassFormula.BetaLUniq.EigA
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.BetaLUniq PI.UnitaryGroupMassFormula.BetaLUniq.EigB
variable {E : Type} [Field E] [NumberField E] [StarRing E]
variable {S : HSpace E}
variable (Λ : Submodule (𝓞 E) S.V)
variable {Λ}

theorem PI.UnitaryGroupMassFormula.BetaLUniq.EigB.XLam_le_loc {g r : ℕ} {T : E} {F : LFlag S r T} (hFC : IsFixedConv Λ g F)
    (Q : HeightOneSpectrum (𝓞 E)) (hgQ : (g : 𝓞 E) ∈ Q.asIdeal) :
    haveI := Q.isPrime;
    XLam Λ F ≤ Formalism.HermitianLatticesTheory.localization₂ Q.asIdeal (Submodule.span (𝓞 E) (Set.range F.fl.e)) := by sorry
