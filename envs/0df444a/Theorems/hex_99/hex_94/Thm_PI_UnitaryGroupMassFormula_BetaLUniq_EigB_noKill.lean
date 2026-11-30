-- Prove2me | Theorems.hex_99.hex_94.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_EigB_noKill
-- name    : PI.UnitaryGroupMassFormula.BetaLUniq.EigB.noKill
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T23:43:58.885502+00:00
-- url     : https://prove2.me/theorems/9994083d-6e61-56df-a6eb-360e2aff1147
-- title:
--   Eig B: no Kill
-- statement:
--   The Eig B construction uses the no Kill property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BetaUniqueness/FlagVectorMemLocalization.lean#L266-L336
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BetaUniqueness/FlagVectorMemLocalization.lean#L266-L336

import Mathlib
import Definitions.hex_49.hex_58.Def_Formalism_PeriodIntegrals_BetaLUniq
import Definitions.hex_fd.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Lemmas
import Definitions.hex_18.hex_98.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_EqZeroOfNormLtOne
import Definitions.hex_6f.hex_4f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_FlagVectorMemLocalization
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
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat IsDedekindDomain
open PI.UnitaryGroupMassFormula.BetaLUniq.EigA
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.BetaLUniq PI.UnitaryGroupMassFormula.BetaLUniq.EigB
variable {E : Type} [Field E] [NumberField E] [StarRing E]
variable {S : HSpace E}
variable (Λ : Submodule (𝓞 E) S.V)
variable {Λ}

theorem PI.UnitaryGroupMassFormula.BetaLUniq.EigB.noKill {g r : ℕ} {T : E} {F : LFlag S r T} (hU : Formalism.HermitianLatticesTheory.IsUnimodular S.hT Λ)
    (hFC : IsFixedConv Λ g F) (P : HeightOneSpectrum (𝓞 E)) (hgP : (g : 𝓞 E) ∈ P.asIdeal)
    (s₀ : 𝓞 E) (hs₀ : s₀ ∉ (conjPrime₂ P).asIdeal) (c : Fin r → 𝓞 E)
    (hc : ∀ l ∈ Λ, ∃ p ∈ P.asIdeal, algebraMap (𝓞 E) E p =
      ∑ a, algebraMap (𝓞 E) E (c a) * S.hT (s₀ • F.fl.e a) l) :
    ∀ a, c a ∈ P.asIdeal := by sorry
