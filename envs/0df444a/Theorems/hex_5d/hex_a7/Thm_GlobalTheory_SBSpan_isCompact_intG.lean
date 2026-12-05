-- Prove2me | Theorems.hex_5d.hex_a7.Thm_GlobalTheory_SBSpan_isCompact_intG
-- name    : GlobalTheory.SBSpan.isCompact_intG
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T10:44:33.834584+00:00
-- url     : https://prove2.me/theorems/5da7f6cf-b1bf-5836-b07e-818941ca5b76
-- title:
--   SBSpan: is Compact int G
-- statement:
--   The SBSpan construction uses the is Compact int G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzBruhatFiniteAdelesMemSpanRestrictedProdu.lean#L17-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzBruhatFiniteAdelesMemSpanRestrictedProdu.lean#L17-L18

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_9d.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatFiniteAdelesMemSpanRestrictedProdu
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
noncomputable section
open GlobalTheory GlobalTheory.SBSpan
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.SBSpan.isCompact_intG (v : Pl F) : IsCompact (intG v : Set (Fv F v)) := by sorry
