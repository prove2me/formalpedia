-- Prove2me | Theorems.hex_8e.hex_73.Thm_KStar_IdealValuations_IsDel_apply_of_congr
-- name    : KStar.IdealValuations.IsDel.apply_of_congr
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T17:26:04.12969+00:00
-- url     : https://prove2.me/theorems/8e73f00f-5b29-5657-9b75-ef1da13c74c1
-- title:
--   Is Del: apply of congr
-- statement:
--   The Is Del construction uses the apply of congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/IdealValuations/DelRay.lean#L21-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/IdealValuations/DelRay.lean#L21-L62

import Definitions.hex_50.hex_81.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_IdealValuations_ExistsUnitOfIsDecomp
import Definitions.hex_bb.hex_ed.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_IdealValuations_DelRay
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

theorem KStar.IdealValuations.IsDel.apply_of_congr {l M : ℕ} (hl : l.Prime) {ι : Type*} [Fintype ι]
    {B : MinusBasis K l ι} {v : HeightOneSpectrum (𝓞 K)}
    {om : (𝓞 K ⧸ v.asIdeal)ˣ →* Multiplicative (ZMod (l ^ M))}
    {del : primeTo v →* Multiplicative (ZMod (l ^ M))} (hdel : IsDel B v om del)
    (a : 𝓞 K) (α : Kˣ) (hα : (α : K) = (a : K)) (r : (𝓞 K ⧸ v.asIdeal)ˣ)
    (hr : Ideal.Quotient.mk v.asIdeal a = r) (h1 : a - 1 ∈ (conjPrime v).asIdeal) :
    ∃ h : toPrincipalIdeal (𝓞 K) K α ∈ primeTo v, del ⟨_, h⟩ = om r := by sorry
