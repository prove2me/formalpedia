-- Prove2me | Theorems.hex_98.hex_e4.Thm_GlobalTheory_TameInertiaCyclic_ratio_mul
-- name    : GlobalTheory.TameInertiaCyclic.ratio_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T20:49:55.67915+00:00
-- url     : https://prove2.me/theorems/98e43f7e-c1a1-57e8-bef0-c7c55ee44d02
-- title:
--   Tame Inertia Cyclic: ratio mul
-- statement:
--   The Tame Inertia Cyclic construction uses the ratio mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/InertiaCyclic.lean#L119-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/InertiaCyclic.lean#L119-L122

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_2f.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CentralIdemCoeff
import Definitions.hex_06.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResEqIff
import Definitions.hex_53.hex_28.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InertiaCyclic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TameInertiaCyclic
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc GlobalTheory.MemLoc.FrobLaws
variable {l : ℕ} [hl : Fact l.Prime]

theorem GlobalTheory.TameInertiaCyclic.ratio_mul (g : GQ l) (x y : Om l) : ratio g (x * y) = ratio g x * ratio g y := by sorry
