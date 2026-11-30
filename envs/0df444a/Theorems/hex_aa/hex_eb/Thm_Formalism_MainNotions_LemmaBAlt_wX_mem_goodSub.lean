-- Prove2me | Theorems.hex_aa.hex_eb.Thm_Formalism_MainNotions_LemmaBAlt_wX_mem_goodSub
-- name    : Formalism.MainNotions.LemmaBAlt.wX_mem_goodSub
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:22:05.151382+00:00
-- url     : https://prove2.me/theorems/aaeb7b2b-60f9-4072-9c16-30986490887a
-- title:
--   Lemma BAlt: w X mem good Sub
-- statement:
--   The Lemma BAlt construction uses the w X mem good Sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/LiftSubstitutionCoeffDivisible.lean#L61-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/LiftSubstitutionCoeffDivisible.lean#L61-L71

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_cb.hex_4d.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_LiftSubstitutionCoeffDivisible
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
variable {O : Type} [CommRing O] [IsDomain O] {σ : Type}

theorem Formalism.MainNotions.LemmaBAlt.wX_mem_goodSub {w : O} {δ : (σ →₀ ℕ) → ℕ} {h0 : δ 0 = 0} {hadd : ∀ a b, δ (a + b) = δ a + δ b}
    (v : σ) (hv : δ (Finsupp.single v 1) = 1) :
    (C (algebraMap O (KK O) w) * X v : MvPolynomial σ (KK O)) ∈ goodSub w δ h0 hadd := by sorry
