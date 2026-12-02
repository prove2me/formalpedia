-- Prove2me | Theorems.hex_af.hex_57.Thm_KStar_IdealValuations_IsDel_surjective
-- name    : KStar.IdealValuations.IsDel.surjective
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T14:02:08.934546+00:00
-- url     : https://prove2.me/theorems/af572307-740c-4e38-b293-1aa96505e5a3
-- title:
--   Is Del: surjective
-- statement:
--   The Is Del construction uses the surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/IdealValuations/DelRay.lean#L64-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/IdealValuations/DelRay.lean#L64-L92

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

theorem KStar.IdealValuations.IsDel.surjective {l M : ℕ} (hl : l.Prime) {ι : Type*} [Fintype ι]
    {B : MinusBasis K l ι} {v : HeightOneSpectrum (𝓞 K)} (hv : conjPrime v ≠ v)
    {om : (𝓞 K ⧸ v.asIdeal)ˣ →* Multiplicative (ZMod (l ^ M))} (hom : Function.Surjective om)
    {del : primeTo v →* Multiplicative (ZMod (l ^ M))} (hdel : IsDel B v om del) :
    Function.Surjective del := by sorry
