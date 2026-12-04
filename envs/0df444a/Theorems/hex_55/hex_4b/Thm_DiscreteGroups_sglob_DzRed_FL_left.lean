-- Prove2me | Theorems.hex_55.hex_4b.Thm_DiscreteGroups_sglob_DzRed_FL_left
-- name    : DiscreteGroups.sglob.DzRed.FL_left
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T10:09:16.570701+00:00
-- url     : https://prove2.me/theorems/554b45ae-d9a6-530b-8ad7-b01c181fae9c
-- title:
--   Dz Red: FL left
-- statement:
--   The Dz Red construction uses the FL left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzRedF.lean#L74-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzRedF.lean#L74-L80

import Mathlib
import Definitions.hex_92.hex_6a.Def_Development_DiscreteGroups_GlobalIrreducibility_ExistsFunctionalNe
import Definitions.hex_44.hex_3a.Def_Development_DiscreteGroups_GlobalIrreducibility_DzRedF
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel GlobalTheory.GLp GlobalTheory.GLq GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Whittaker GroundTheory.Automorphic
  GlobalTheory.LocLanglands
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzRed
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {E : Type} [Field E] [NumberField E] {w : HeightOneSpectrum (𝓞 E)} {g : ℕ} [Fact g.Prime]
  (i : ℚ_[g] ≃+* w.adicCompletion E) (hi : Continuous i)
  {ψ₀ : AddChar (ZMod g) Circle} {ψ : AddChar (w.adicCompletion E) Circle}
variable {m : ℕ} {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
    (π : Representation ℂ (GL (Fin (m + 1)) (w.adicCompletion E)) V)
    (ρ₀ : Representation ℂ (GL (Fin m) (w.adicCompletion E)) V') (L : Module.Dual ℂ V) (l' : Module.Dual ℂ V')

theorem DiscreteGroups.sglob.DzRed.FL_left (hL : IsFunctional ψ π L) (hl' : IsFunctional ψ⁻¹ ρ₀ l') (y : V) (v' : V')
    {u : GL (Fin m) (w.adicCompletion E)} (hu : u ∈ unipB (w.adicCompletion E) (Fin m)) (h : GL (Fin m) (w.adicCompletion E)) :
    FL π ρ₀ L l' y v' (u * h) = FL π ρ₀ L l' y v' h := by sorry
