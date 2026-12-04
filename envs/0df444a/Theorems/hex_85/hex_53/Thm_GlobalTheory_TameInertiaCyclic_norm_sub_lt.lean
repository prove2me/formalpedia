-- Prove2me | Theorems.hex_85.hex_53.Thm_GlobalTheory_TameInertiaCyclic_norm_sub_lt
-- name    : GlobalTheory.TameInertiaCyclic.norm_sub_lt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T21:26:31.87618+00:00
-- url     : https://prove2.me/theorems/8553e8fa-bd88-537f-8d37-a7a4656135e9
-- title:
--   Tame Inertia Cyclic: norm sub lt
-- statement:
--   The Tame Inertia Cyclic construction uses the norm sub lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/InertiaCyclic.lean#L55-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/InertiaCyclic.lean#L55-L78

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

theorem GlobalTheory.TameInertiaCyclic.norm_sub_lt (K : FinExt l) (g : GQ l) (hg : ∀ x ∈ K0 K, g x = x) (x : Om l) (hxK : x ∈ K.1)
    (hx : ‖x‖ ≤ 1) : ‖g x - x‖ < 1 := by sorry
