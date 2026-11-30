-- Prove2me | Theorems.hex_72.hex_21.Thm_GlobalTheory_BeRead_mI_C_mul
-- name    : GlobalTheory.BeRead.mI_C_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T21:30:04.655272+00:00
-- url     : https://prove2.me/theorems/7221d9a6-b654-5c92-bc4f-d9fe73c11982
-- title:
--   Be Read: m I C mul
-- statement:
--   The Be Read construction uses the m I C mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FrobeniusMapSubstPair.lean#L90-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FrobeniusMapSubstPair.lean#L90-L93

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

theorem GlobalTheory.BeRead.mI_C_mul {ι : Type} [Finite ι] (a : FormalGroupSystem.K0 p) (f : MvPowerSeries ι (FormalGroupSystem.K0 p)) :
    mI (C a * f) = C (φ a) * mI f := by sorry
