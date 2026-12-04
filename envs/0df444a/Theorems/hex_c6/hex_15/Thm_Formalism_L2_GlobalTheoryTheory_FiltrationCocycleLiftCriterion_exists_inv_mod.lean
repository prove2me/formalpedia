-- Prove2me | Theorems.hex_c6.hex_15.Thm_Formalism_L2_GlobalTheoryTheory_FiltrationCocycleLiftCriterion_exists_inv_mod
-- name    : Formalism.L2.GlobalTheoryTheory.FiltrationCocycleLiftCriterion.exists_inv_mod
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:14:30.370532+00:00
-- url     : https://prove2.me/theorems/c615c547-ec31-5a46-a403-934098994aa6
-- title:
--   Filtration Cocycle Lift Criterion: exists inv mod
-- statement:
--   The Filtration Cocycle Lift Criterion construction uses the exists inv mod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL2/TotallyComplexOfNoReal.lean#L32-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL2/TotallyComplexOfNoReal.lean#L32-L45

import Definitions.hex_ad.hex_83.Def_Formalism_LocalToGlobal_GlobalTheory_GL2_Statement
import Definitions.hex_d0.hex_5f.Def_Formalism_SharpRestriction_GlobalSchurBounds_FirstClaimLemmaTwoFourOfLemmaTwoThree
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_cb.hex_38.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_Principal
import Definitions.hex_7f.hex_a6.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_SplitK
import Definitions.hex_bc.hex_b5.Def_Formalism_UnipotentAdelicQuotients_ClassNumberQuad
import Definitions.hex_37.hex_c4.Def_Formalism_LocalToGlobal_GlobalTheory_GL2_TotallyComplexOfNoReal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.FiltrationCocycleLiftCriterion
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ShortIntervalPrimes NumberField
variable {K0 : Type} [Field K0] [NumberField K0]

theorem Formalism.L2.GlobalTheoryTheory.FiltrationCocycleLiftCriterion.exists_inv_mod (qq : Ideal (𝓞 K0)) (a : 𝓞 K0) (ha : Ideal.span {a} ⊔ qq = ⊤) :
    ∃ c : 𝓞 K0, c ≠ 0 ∧ c * a - 1 ∈ qq := by sorry
