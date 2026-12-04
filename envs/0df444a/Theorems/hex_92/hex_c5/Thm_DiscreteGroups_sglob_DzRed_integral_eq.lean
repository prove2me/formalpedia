-- Prove2me | Theorems.hex_92.hex_c5.Thm_DiscreteGroups_sglob_DzRed_integral_eq
-- name    : DiscreteGroups.sglob.DzRed.integral_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T02:49:23.222575+00:00
-- url     : https://prove2.me/theorems/92c5e880-f299-5a97-b145-c3ccbe148d19
-- title:
--   Dz Red: integral eq
-- statement:
--   The Dz Red construction uses the integral eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzRedInt.lean#L183-L246
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzRedInt.lean#L183-L246

import Mathlib
import Definitions.hex_3c.hex_81.Def_Development_DiscreteGroups_GlobalIrreducibility_DzIsoKO
import Definitions.hex_fa.hex_be.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ValuationDetOfMemKO
import Definitions.hex_11.hex_38.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasExponentZeroIff_7c7b69a025385da3
import Definitions.hex_16.hex_11.Def_Development_DiscreteGroups_GlobalIrreducibility_DzRedInt
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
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
open NumberField IsDedekindDomain ValuativeRel GlobalTheory.GLp GlobalTheory.GLq GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocLanglands
open scoped Pointwise
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzRed
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
local notation "NK₁[" k ", " m "]" =>
  ((unipB k (Fin m) : Set (GL (Fin m) k)) * (KOne k (Fin m) : Set (GL (Fin m) k)))
variable {E : Type} [Field E] [NumberField E] {w : HeightOneSpectrum (𝓞 E)} {g : ℕ} [Fact g.Prime]
variable (i : ℚ_[g] ≃+* w.adicCompletion E) (hi : Continuous i)
include hi

theorem DiscreteGroups.sglob.DzRed.integral_eq {m : ℕ}
    (I : (GL (Fin m) (w.adicCompletion E) → ℂ) →ₗ[ℂ] ℂ) (hI : IsInvIntegral I) (F : GL (Fin m) (w.adicCompletion E) → ℂ)
    (h1 : ∀ u ∈ unipB (w.adicCompletion E) (Fin m), ∀ x, F (u * x) = F x)
    (h2 : ∀ x, ∀ k ∈ KOne (w.adicCompletion E) (Fin m), F (x * k) = F x)
    (h3 : ∀ x, F x ≠ 0 → ∃ u ∈ unipB (w.adicCompletion E) (Fin m), ∃ k ∈ KO (w.adicCompletion E) (Fin m), x = u * k)
    (s : Gn g m → GL (Fin m) ℤ_[g]) (hs : ∀ κ, GlobalTheory.GLp.red g m (s κ) = κ) :
    (Nat.card (unipB (ZMod g) (Fin m)) : ℂ) * I F =
      I (Set.indicator ((unipB (w.adicCompletion E) (Fin m) : Set _) * (KOne (w.adicCompletion E) (Fin m) : Set _)) 1) *
        ∑ κ : Gn g m, F (Matrix.GeneralLinearGroup.map i.toRingHom (GlobalTheory.GLp.inc g m (s κ))) := by sorry
