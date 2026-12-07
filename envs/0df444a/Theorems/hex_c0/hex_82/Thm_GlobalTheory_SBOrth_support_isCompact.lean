-- Prove2me | Theorems.hex_c0.hex_82.Thm_GlobalTheory_SBOrth_support_isCompact
-- name    : GlobalTheory.SBOrth.support_isCompact
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T13:48:02.347567+00:00
-- url     : https://prove2.me/theorems/c08221d0-1448-5d1b-805c-0a08c309fe9a
-- title:
--   SBOrth: support is Compact
-- statement:
--   The SBOrth construction uses the support is Compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocallyConstantCharactersSeparate.lean#L86-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocallyConstantCharactersSeparate.lean#L86-L91

import Mathlib
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaOn
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_b7.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocallyConstantCharactersSeparate
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling GlobalTheory.ThK.Bot
open Formalism.L2.Host (aboveF)
open Formalism.UG (IsUnifV qV)
open GlobalTheory GlobalTheory.SBOrth
open Set Function
variable {Z : Type} [TopologicalSpace Z]

theorem GlobalTheory.SBOrth.support_isCompact {f : Z → ℂ} (hf : f ∈ SB Z) : IsCompact (support f) := by sorry
