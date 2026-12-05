-- Prove2me | Theorems.hex_6c.hex_5d.Thm_GlobalTheory_TwU_resV_CX_off
-- name    : GlobalTheory.TwU.resV_CX_off
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:43:45.799845+00:00
-- url     : https://prove2.me/theorems/6c5d0105-81d6-5929-9746-f2feae599290
-- title:
--   Tw U: res V CX off
-- statement:
--   The Tw U construction uses the res V CX off property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HasSubstCoordZA.lean#L44-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HasSubstCoordZA.lean#L44-L47

import Mathlib
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_9a.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsPlaceCofactorValuationLowerBound
import Definitions.hex_fc.hex_19.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_LocalLevelIsKOneAtT
import Definitions.hex_a3.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HasSubstCoordZA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TwU
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.FrobeniusOrbits Classical Formalism.L2.KerInert.Loc

theorem GlobalTheory.TwU.resV_CX_off {ι κ R : Type} [CommRing R] [Finite ι] {f : κ → ι} (hf : Function.Injective f) (c : R) (i : ι)
    (hi : ∀ k, f k ≠ i) :
    resV f (MvPowerSeries.C c * MvPowerSeries.X i : MvPowerSeries ι R) = 0 := by sorry
