-- Prove2me | Theorems.hex_84.hex_b0.Thm_KStar_IdealValuations_exists_unit_div_conj
-- name    : KStar.IdealValuations.exists_unit_div_conj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T13:42:51.397151+00:00
-- url     : https://prove2.me/theorems/84b0eab3-04a2-56bf-90b0-0fb4ed613848
-- title:
--   Ideal Valuations: exists unit div conj
-- statement:
--   The Ideal Valuations construction uses the exists unit div conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/IdealValuations/ExistsUnitDivConj.lean#L11-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/IdealValuations/ExistsUnitDivConj.lean#L11-L28

import Definitions.hex_bf.hex_9c.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_IdealValuations_ConjCount
import Definitions.hex_cc.hex_1f.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_IdealValuations_Residue
import Definitions.hex_02.hex_a0.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_IdealValuations_ExistsUnitDivConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.IsCMField NumberField.Units IsDedekindDomain
open scoped nonZeroDivisors
open KStar KStar.IdealValuations
variable {K : Type*} [Field K] [NumberField K] [IsCMField K]

theorem KStar.IdealValuations.exists_unit_div_conj (v : HeightOneSpectrum (𝓞 K)) {A b : IdealGroup K}
    (hA : A ∈ primeTo v) (hb : b ∈ fromBase K) {α : Kˣ}
    (h : A = toPrincipalIdeal (𝓞 K) K α * b) :
    ∃ u : (locAt v.asIdeal)ˣ, ((u : locAt v.asIdeal) : K) = (α : K) / complexConj K (α : K) := by sorry
