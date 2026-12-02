-- Prove2me | Theorems.hex_a8.hex_60.Thm_GlobalTheory_BeRead_isBe0_map
-- name    : GlobalTheory.BeRead.isBe0_map
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:16:39.292211+00:00
-- url     : https://prove2.me/theorems/a860c54c-732d-591f-9cec-b32eaaf7eba4
-- title:
--   Be Read: is Be0 map
-- statement:
--   The Be Read construction uses the is Be0 map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FrobeniusMapSubstPair.lean#L119-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FrobeniusMapSubstPair.lean#L119-L155

import Mathlib
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_e0.hex_e0.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_ExistsCoprimePowEqOne
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_9a.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsPlaceCofactorValuationLowerBound
import Definitions.hex_4f.hex_41.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ModelsOK
import Definitions.hex_47.hex_83.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Cobdry
import Definitions.hex_25.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DualOm
import Definitions.hex_f2.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FrobeniusMapSubstPair
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.FrobeniusOrbits GlobalTheory.TwU Classical
noncomputable section
open GlobalTheory GlobalTheory.BeRead
open MvPowerSeries
variable {p : ℕ} [hp : Fact p.Prime]
local notation "φ" => Formalism.L2.G.Pend.k0ToC p

theorem GlobalTheory.BeRead.isBe0_map : ∀ (p : ℕ) [Fact p.Prime] (σ : ℂ_[p] →+* ℂ_[p]), GlobalTheory.ThBe0.IsFrob σ →
    (∀ x : FormalGroupSystem.WW p, σ (Formalism.L2.G.Pend.wToC p x) = Formalism.L2.G.Pend.wToC p (sigW p x)) →
    ∀ be : MvPowerSeries (Fin 2) (FormalGroupSystem.K0 p), BeProp p be →
      GlobalTheory.ThBe0.IsBe0 σ (MvPowerSeries.map (Formalism.L2.G.Pend.k0ToC p) be) := by sorry
