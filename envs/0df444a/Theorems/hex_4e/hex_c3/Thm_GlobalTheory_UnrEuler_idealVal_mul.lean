-- Prove2me | Theorems.hex_4e.hex_c3.Thm_GlobalTheory_UnrEuler_idealVal_mul
-- name    : GlobalTheory.UnrEuler.idealVal_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T10:21:52.182156+00:00
-- url     : https://prove2.me/theorems/4ec32281-3d41-5674-9911-15b32f88e1d9
-- title:
--   Unr Euler: ideal Val mul
-- statement:
--   The Unr Euler construction uses the ideal Val mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocCharEqValZpow.lean#L102-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocCharEqValZpow.lean#L102-L112

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_41.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCharEqValZpow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UnrEuler
open NumberField IsDedekindDomain GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped nonZeroDivisors
open Formalism.L2.Host (aboveF)
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.UnrEuler.idealVal_mul (ν : Chr F E) {I J : FractionalIdeal (𝓞 E)⁰ E} (hI : I ≠ 0) (hJ : J ≠ 0) :
    idealVal ν (I * J) = idealVal ν I * idealVal ν J := by sorry
