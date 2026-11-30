-- Prove2me | Theorems.hex_b4.hex_ab.Thm_GlobalTheory_BeRead_frobenius_map_subst_pair
-- name    : GlobalTheory.BeRead.frobenius_map_subst_pair
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T21:30:05.118604+00:00
-- url     : https://prove2.me/theorems/b4ab3564-abee-5367-a80a-8474a60ac898
-- title:
--   Be Read: frobenius map subst pair
-- statement:
--   The Be Read construction uses the frobenius map subst pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FrobeniusMapSubstPair.lean#L99-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FrobeniusMapSubstPair.lean#L99-L110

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

theorem GlobalTheory.BeRead.frobenius_map_subst_pair {κ : Type} [Finite κ] (be : MvPowerSeries (Fin 2) (FormalGroupSystem.K0 p)) {x y : MvPowerSeries κ (FormalGroupSystem.K0 p)}
    (hx : constantCoeff x = 0) (hy : constantCoeff y = 0) :
    mI (sub2 p be x y) = GlobalTheory.ThBe0.at2 (map φ be) (mI x) (mI y) := by sorry
