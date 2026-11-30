-- Prove2me | Theorems.hex_59.hex_0a.Thm_GlobalTheory_FinalJoin_not_isUnit_natCast_prime_ringOfIntegers
-- name    : GlobalTheory.FinalJoin.not_isUnit_natCast_prime_ringOfIntegers
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:15:57.046226+00:00
-- url     : https://prove2.me/theorems/590a5c06-029d-5859-a2ea-5e0478d5a8e3
-- title:
--   Final Join: not is Unit nat Cast prime ring Of Integers
-- statement:
--   The Final Join construction uses the not is Unit nat Cast prime ring Of Integers property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/NotIsUnitNatCastPrimeRingOfIntegers.lean#L12-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/NotIsUnitNatCastPrimeRingOfIntegers.lean#L12-L17

import Mathlib
import Definitions.hex_52.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_XiValIffXiAt
import Definitions.hex_b0.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthTie
import Definitions.hex_bd.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Jets_EmbShortThLeThetaPlain
import Definitions.hex_86.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NotIsUnitNatCastPrimeRingOfIntegers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj GlobalTheory.FinalJoin GlobalTheory.CompRat
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FinalJoin

theorem GlobalTheory.FinalJoin.not_isUnit_natCast_prime_ringOfIntegers (K : Type*) [Field K] [NumberField K] {p : ℕ} (hp : p.Prime) :
    ¬ IsUnit ((p : ℕ) : 𝓞 K) := by sorry
