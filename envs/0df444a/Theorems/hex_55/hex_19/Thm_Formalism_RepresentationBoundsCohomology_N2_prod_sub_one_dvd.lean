-- Prove2me | Theorems.hex_55.hex_19.Thm_Formalism_RepresentationBoundsCohomology_N2_prod_sub_one_dvd
-- name    : Formalism.RepresentationBoundsCohomology.N2.prod_sub_one_dvd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T19:24:42.731797+00:00
-- url     : https://prove2.me/theorems/55198418-3f0c-466e-8a70-ea198a425b74
-- title:
--   N2: prod sub one dvd
-- statement:
--   The N2 construction uses the prod sub one dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/LagrangeExtensionCocycles/ExtensionCocycleProofs/UnitLemmaCaseALevelZero.lean#L47-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/LagrangeExtensionCocycles/ExtensionCocycleProofs/UnitLemmaCaseALevelZero.lean#L47-L138

import Definitions.hex_d7.hex_b4.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_ExtensionCocycleProofs_MemSpanOfFrobeniusMemSpan
import Definitions.hex_a9.hex_d3.Def_Formalism_ResultantValuation_ResultantAdjugateProofs_Window
import Definitions.hex_a3.hex_f6.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_ExtensionCocycleProofs_UnitLemmaCaseALevelZero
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

theorem Formalism.RepresentationBoundsCohomology.N2.prod_sub_one_dvd (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ≠ 2) (u : ℤ_[ℓ]ˣ)
    (hv : PadicInt.valuation ((u : ℤ_[ℓ]) - 1) = 1) (a : ℕ) :
    (∏ i ∈ Finset.Icc 1 a, (1 - (u : ℤ_[ℓ]) ^ i)) ∣ (ℓ : ℤ_[ℓ]) ^ (a + padicValNat ℓ a.factorial) := by sorry
