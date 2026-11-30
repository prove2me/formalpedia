-- Prove2me | Theorems.hex_87.hex_d5.Thm_KStar_IdealValuations_IsDel_values
-- name    : KStar.IdealValuations.IsDel.values
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T13:50:08.718901+00:00
-- url     : https://prove2.me/theorems/87d510de-f994-5af7-94ad-f9c40e708c34
-- title:
--   Is Del: values
-- statement:
--   The Is Del construction uses the values property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/IdealValuations/ExistsUnitOfIsDecomp.lean#L20-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/IdealValuations/ExistsUnitOfIsDecomp.lean#L20-L52

import Definitions.hex_02.hex_a0.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_IdealValuations_ExistsUnitDivConj
import Mathlib
import Definitions.hex_50.hex_81.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_IdealValuations_ExistsUnitOfIsDecomp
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

theorem KStar.IdealValuations.IsDel.values {l M : ℕ} (hl : l.Prime) {ι : Type*} [Fintype ι]
    {B : MinusBasis K l ι} {v : HeightOneSpectrum (𝓞 K)}
    {om : (𝓞 K ⧸ v.asIdeal)ˣ →* Multiplicative (ZMod (l ^ M))}
    {del : primeTo v →* Multiplicative (ZMod (l ^ M))} (hdel : IsDel B v om del) :
    (∀ (α : Kˣ) (hα : toPrincipalIdeal (𝓞 K) K α ∈ primeTo v) (u : (locAt v.asIdeal)ˣ),
      ((u : locAt v.asIdeal) : K) = (α : K) / complexConj K (α : K) →
        del ⟨_, hα⟩ = om (residueUnit v.asIdeal u)) ∧
    (∀ A : primeTo v, (A : IdealGroup K) ∈ fromBase K → del A = 1) ∧
    (∀ (i : ι) (hi : B.aa i ∈ primeTo v), del ⟨_, hi⟩ = 1) := by sorry
