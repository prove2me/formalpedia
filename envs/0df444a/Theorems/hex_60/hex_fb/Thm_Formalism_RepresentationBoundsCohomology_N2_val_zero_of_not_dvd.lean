-- Prove2me | Theorems.hex_60.hex_fb.Thm_Formalism_RepresentationBoundsCohomology_N2_val_zero_of_not_dvd
-- name    : Formalism.RepresentationBoundsCohomology.N2.val_zero_of_not_dvd
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T20:21:25.880316+00:00
-- url     : https://prove2.me/theorems/60fb0756-8628-5a03-becb-06024d024e95
-- title:
--   N2: val zero of not dvd
-- statement:
--   The N2 construction uses the val zero of not dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/LagrangeExtensionCocycles/ExtensionCocycleProofs/SecondDescentFreePartHolds.lean#L9-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/LagrangeExtensionCocycles/ExtensionCocycleProofs/SecondDescentFreePartHolds.lean#L9-L19

import Definitions.hex_a3.hex_f6.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_ExtensionCocycleProofs_UnitLemmaCaseALevelZero
import Definitions.hex_da.hex_5b.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_ExtensionCocycleProofs_SecondDescentFreePartHolds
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

theorem Formalism.RepresentationBoundsCohomology.N2.val_zero_of_not_dvd {ℓ : ℕ} [Fact ℓ.Prime] {x : ℤ_[ℓ]} (h : ¬ (ℓ : ℤ_[ℓ]) ∣ x) :
    x ≠ 0 ∧ x.valuation = 0 := by sorry
