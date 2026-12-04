-- Prove2me | Theorems.hex_4a.hex_25.Thm_DiscreteGroups_sglob_DzType_g_not_mem_sq
-- name    : DiscreteGroups.sglob.DzType.g_not_mem_sq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T01:14:12.50897+00:00
-- url     : https://prove2.me/theorems/4a255e02-7d94-58b9-811f-35819e1ae2bd
-- title:
--   Dz Type: g not mem sq
-- statement:
--   The Dz Type construction uses the g not mem sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzGalW.lean#L14-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzGalW.lean#L14-L52

import Mathlib
import Definitions.hex_13.hex_1b.Def_Development_DiscreteGroups_GlobalIrreducibility_DzNormV
import Definitions.hex_1b.hex_09.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGalW
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual
set_option linter.all false
noncomputable section
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType
variable {E : Type} [Field E] [NumberField E] (w : HeightOneSpectrum (𝓞 E)) (g : ℕ) [hg : Fact g.Prime]

theorem DiscreteGroups.sglob.DzType.g_not_mem_sq (i : ℚ_[g] ≃+* w.adicCompletion E) (hi : Continuous i) :
    ((g : ℕ) : 𝓞 E) ∉ w.asIdeal ^ 2 := by sorry
