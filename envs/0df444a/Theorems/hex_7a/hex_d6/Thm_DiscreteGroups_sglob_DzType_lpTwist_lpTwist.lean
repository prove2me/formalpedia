-- Prove2me | Theorems.hex_7a.hex_d6.Thm_DiscreteGroups_sglob_DzType_lpTwist_lpTwist
-- name    : DiscreteGroups.sglob.DzType.lpTwist_lpTwist
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:27:28.487477+00:00
-- url     : https://prove2.me/theorems/7ad6ad98-4fe9-53c2-8983-38d09cc5a764
-- title:
--   Dz Type: lp Twist lp Twist
-- statement:
--   The Dz Type construction uses the lp Twist lp Twist property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LpTwistLpTwist.lean#L20-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LpTwistLpTwist.lean#L20-L26

import Mathlib
import Definitions.hex_13.hex_6b.Def_Development_DiscreteGroups_GlobalIrreducibility_DzMatchCut
import Definitions.hex_f3.hex_00.Def_Development_DiscreteGroups_GlobalIrreducibility_LpTwistLpTwist
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial GlobalTheory.WeilDeligne GlobalTheory.LocGL GlobalTheory.LocLanglands GlobalTheory.GLq
  GlobalTheory.PRep GlobalTheory.SplitWeil Module
set_option linter.all false
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}

theorem DiscreteGroups.sglob.DzType.lpTwist_lpTwist (x : WD h) (α β : Weil h →* ℂˣ) (hα : IsSmooth α) (hβ : IsSmooth β) (hαβ : IsSmooth (α * β)) :
    (x.lpTwist α hα).lpTwist β hβ = x.lpTwist (α * β) hαβ := by sorry
