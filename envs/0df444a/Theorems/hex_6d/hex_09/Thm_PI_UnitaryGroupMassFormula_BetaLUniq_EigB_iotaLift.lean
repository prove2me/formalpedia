-- Prove2me | Theorems.hex_6d.hex_09.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_EigB_iotaLift
-- name    : PI.UnitaryGroupMassFormula.BetaLUniq.EigB.iotaLift
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T19:55:08.798875+00:00
-- url     : https://prove2.me/theorems/6d092ed7-f892-5161-88b8-8f10049e554e
-- title:
--   Eig B: iota Lift
-- statement:
--   The Eig B construction uses the iota Lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BetaUniqueness/FlagVectorMemLocalization.lean#L474-L546
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BetaUniqueness/FlagVectorMemLocalization.lean#L474-L546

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

theorem PI.UnitaryGroupMassFormula.BetaLUniq.EigB.iotaLift {g r : ℕ} {T T' : E} {F : LFlag S r T} {F' : LFlag S r T'}
    {ξ : Matrix (Fin (r + 1)) (Fin (r + 1)) (𝓞 E)} (hU : Formalism.HermitianLatticesTheory.IsUnimodular S.hT Λ)
    (hFC : IsFixedConv Λ g F) (hA : AdmWit Λ g F F' ξ) (P : HeightOneSpectrum (𝓞 E))
    (hgP : (g : 𝓞 E) ∈ P.asIdeal) (x' : S.V) (hx'Λ : x' ∈ Λ) (hx'o : x' ∈ orth S (Xsp F')) :
    ∃ t : 𝓞 E, t ∉ P.asIdeal ∧ ∃ l ∈ Lrep Λ F, l - t • x' ∈ Ideal.span {(g : 𝓞 E)} • Λ := by sorry
