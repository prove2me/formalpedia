-- Prove2me | Theorems.hex_9e.hex_4d.Thm_GlobalTheory_UnrEuler_locChar_eq_val_zpow
-- name    : GlobalTheory.UnrEuler.locChar_eq_val_zpow
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T10:21:15.873848+00:00
-- url     : https://prove2.me/theorems/9e4dbd8a-dcc9-5039-8e7d-4c8778400253
-- title:
--   Unr Euler: loc Char eq val zpow
-- statement:
--   The Unr Euler construction uses the loc Char eq val zpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocCharEqValZpow.lean#L59-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocCharEqValZpow.lean#L59-L75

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

theorem GlobalTheory.UnrEuler.locChar_eq_val_zpow {ν : Chr F E} {w : HeightOneSpectrum (𝓞 E)} (h : UnrAt ν w)
    {b : (w.adicCompletion E)ˣ} {k : ℤ} (hb : Valued.v (b : w.adicCompletion E) = WithZero.exp (-k)) :
    locChar ν w b = val ν w ^ k := by sorry
