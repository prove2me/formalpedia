-- Prove2me | Theorems.hex_4f.hex_da.Thm_UpperTheory_V_Lit_KT_quotInt_add
-- name    : UpperTheory.V.Lit.KT.quotInt_add
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T15:44:13.149308+00:00
-- url     : https://prove2.me/theorems/4fda3025-f92f-5212-b2ce-638e9ec07a66
-- title:
--   KT: quot Int add
-- statement:
--   The KT construction uses the quot Int add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/CocycleCoefficients/PetAdjQuot.lean#L210-L216
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/CocycleCoefficients/PetAdjQuot.lean#L210-L216

import Definitions.hex_7d.hex_9c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_AutomorphicRankinSelberg_VolMap
import Definitions.hex_36.hex_05.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_AutomorphicRankinSelberg_StripIm
import Definitions.hex_0e.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_AutomorphicRankinSelberg_TailFin
import Definitions.hex_46.hex_8d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_AutomorphicRankinSelberg_FdNull
import Definitions.hex_c6.hex_1c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_AutomorphicRankinSelberg_FdCount
import Definitions.hex_1d.hex_65.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_AutomorphicRankinSelberg_VolumeOpenPosUpperHalfPlane
import Definitions.hex_9e.hex_56.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_CocycleCoefficients_PetAdjQuot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set UpperHalfPlane CongruenceSubgroup UpperTheory.V.Af
open scoped MatrixGroups ENNReal
open UpperTheory UpperTheory.V UpperTheory.V.Lit UpperTheory.V.Lit.KT

theorem UpperTheory.V.Lit.KT.quotInt_add (H : Subgroup SL(2, ℤ)) [H.FiniteIndex] {φ ψ : ℍ → ℂ} (hc : Continuous φ) {C : ℝ}
    (hb : ∀ z, ‖φ z‖ ≤ C) (hc' : Continuous ψ) {C' : ℝ} (hb' : ∀ z, ‖ψ z‖ ≤ C') :
    quotInt H (fun z => φ z + ψ z) = quotInt H φ + quotInt H ψ := by sorry
