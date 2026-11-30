-- Prove2me | Theorems.hex_88.hex_4b.Thm_PI_AlgValsFin_W_ordF_eq_of_classOf
-- name    : PI.AlgValsFin.W.ordF_eq_of_classOf
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-24T22:13:45.835409+00:00
-- url     : https://prove2.me/theorems/884b9b5c-7b52-4722-9735-e93d22356224
-- title:
--   W: ord F eq of class Of
-- statement:
--   The W construction uses the ord F eq of class Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/AlgebraicValuesFinite/OrdFEqOfClassOf.lean#L37-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/AlgebraicValuesFinite/OrdFEqOfClassOf.lean#L37-L42

import Definitions.hex_5b.hex_f6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AlgebraicValuesFinite_ClassSame
import Definitions.hex_0b.hex_ef.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AlgebraicValuesFinite_OrdFEqOfClassOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR
open PI PI.AlgValsFin PI.AlgValsFin.W
variable {L : Type} [Field L] [NumberField L]

theorem PI.AlgValsFin.W.ordF_eq_of_classOf (a : Ideles L) (ha : classOf L a = 1) :
    ∃ k : Lˣ, ∀ w : HeightOneSpectrum (𝓞 L), ordF w k = ordAt L w a := by sorry
