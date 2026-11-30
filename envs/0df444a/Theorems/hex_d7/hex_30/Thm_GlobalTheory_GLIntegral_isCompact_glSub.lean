-- Prove2me | Theorems.hex_d7.hex_30.Thm_GlobalTheory_GLIntegral_isCompact_glSub
-- name    : GlobalTheory.GLIntegral.isCompact_glSub
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T13:39:47.453583+00:00
-- url     : https://prove2.me/theorems/d7300d5d-3c6d-5435-954b-72d0a9b2dcdc
-- title:
--   GLIntegral: is Compact gl Sub
-- statement:
--   The GLIntegral construction uses the is Compact gl Sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsIsOpenIsCompact.lean#L41-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsIsOpenIsCompact.lean#L41-L59

import Mathlib
import Definitions.hex_92.hex_52.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCompactAdeleRingModNumberField
import Definitions.hex_1d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIsOpenIsCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Polynomial
open GlobalTheory GlobalTheory.GLIntegral
variable {A : Type} [CommRing A] {ι : Type} [Fintype ι] [DecidableEq ι]
variable [TopologicalSpace A] [IsTopologicalRing A]

theorem GlobalTheory.GLIntegral.isCompact_glSub [T2Space A] (S : Subring A) (hS : IsCompact (S : Set A)) :
    IsCompact (glSub (ι := ι) S : Set (GL ι A)) := by sorry
