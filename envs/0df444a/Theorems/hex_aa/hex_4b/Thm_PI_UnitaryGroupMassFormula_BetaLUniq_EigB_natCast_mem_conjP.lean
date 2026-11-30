-- Prove2me | Theorems.hex_aa.hex_4b.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_EigB_natCast_mem_conjP
-- name    : PI.UnitaryGroupMassFormula.BetaLUniq.EigB.natCast_mem_conjP
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T19:56:16.94491+00:00
-- url     : https://prove2.me/theorems/aa4b5e0a-350e-4114-9489-612772985d8b
-- title:
--   Eig B: nat Cast mem conj P
-- statement:
--   The Eig B construction uses the nat Cast mem conj P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BetaUniqueness/FlagVectorMemLocalization.lean#L44-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BetaUniqueness/FlagVectorMemLocalization.lean#L44-L46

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

theorem PI.UnitaryGroupMassFormula.BetaLUniq.EigB.natCast_mem_conjP (P : HeightOneSpectrum (𝓞 E)) (g : ℕ) (hg : (g : 𝓞 E) ∈ P.asIdeal) :
    (g : 𝓞 E) ∈ (conjPrime₂ P).asIdeal := by sorry
