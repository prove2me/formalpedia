-- Prove2me | Theorems.hex_af.hex_ac.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_EigB_cong
-- name    : PI.UnitaryGroupMassFormula.BetaLUniq.EigB.cong
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T04:30:16.352303+00:00
-- url     : https://prove2.me/theorems/afac32d8-a01d-4c6d-a02a-1667ff875548
-- title:
--   Eig B: cong
-- statement:
--   The Eig B construction uses the cong property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BetaUniqueness/FlagVectorMemLocalization.lean#L563-L601
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BetaUniqueness/FlagVectorMemLocalization.lean#L563-L601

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

theorem PI.UnitaryGroupMassFormula.BetaLUniq.EigB.cong {g r : ℕ} {T T' : E} {F : LFlag S r T} {F' F'' : LFlag S r T'}
    {ξ' ξ'' : Matrix (Fin (r + 1)) (Fin (r + 1)) (𝓞 E)} (β₁ β₂ : S.V ≃ₗ[E] S.V)
    (hU : Formalism.HermitianLatticesTheory.IsUnimodular S.hT Λ) (hFC : IsFixedConv Λ g F) (hA' : AdmWit Λ g F F' ξ')
    (hA'' : AdmWit Λ g F F'' ξ'') (hP1 : IsPair Λ F F' F'' β₁ g) (hP2 : IsPair Λ F F' F'' β₂ g)
    (P : HeightOneSpectrum (𝓞 E)) (hgP : (g : 𝓞 E) ∈ P.asIdeal) (y : S.V) (hyΛ : y ∈ Λ)
    (hyo : y ∈ orth S (Xsp F')) :
    ∃ s : 𝓞 E, s ∉ P.asIdeal ∧
      s • (β₁.symm (β₂ y) - y) ∈ Ideal.span {(g : 𝓞 E)} • Λ ⊔ XLam Λ F' := by sorry
