-- Prove2me | Theorems.hex_51.hex_71.Thm_Formalism_RepresentationBoundsCohomology_N2_dvd_pow_of_val
-- name    : Formalism.RepresentationBoundsCohomology.N2.dvd_pow_of_val
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T19:29:35.190279+00:00
-- url     : https://prove2.me/theorems/5171ff37-a8f8-4d2a-aee8-88b013835bec
-- title:
--   N2: dvd pow of val
-- statement:
--   The N2 construction uses the dvd pow of val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/LagrangeExtensionCocycles/ExtensionCocycleProofs/MemSpanOfFrobeniusMemSpan.lean#L131-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/LagrangeExtensionCocycles/ExtensionCocycleProofs/MemSpanOfFrobeniusMemSpan.lean#L131-L139

import Definitions.hex_6d.hex_fa.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_Statement
import Definitions.hex_88.hex_54.Def_Formalism_LagrangeIdealLifts_LiftLagrangeIdealInt
import Definitions.hex_1d.hex_35.Def_Formalism_WindowSums_PowerSeriesRelationList
import Definitions.hex_d7.hex_b4.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_ExtensionCocycleProofs_MemSpanOfFrobeniusMemSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.N2
open Polynomial
variable {ℓ : ℕ} [Fact ℓ.Prime] {A : Type} [CommRing A] [Algebra ℤ_[ℓ] A] {G : GBase ℓ A}
  {D : Type} [AddCommGroup D] [Module A D] [Module ℤ_[ℓ] D] [IsScalarTower ℤ_[ℓ] A D]

theorem Formalism.RepresentationBoundsCohomology.N2.dvd_pow_of_val {c : ℤ_[ℓ]} (hc : c ≠ 0) {v : ℕ} (hv : c.valuation = v) :
    c ∣ (ℓ : ℤ_[ℓ]) ^ v := by sorry
