-- Prove2me | Theorems.hex_4f.hex_10.Thm_GlobalTheory_SerSys_LabLoc_actK_one_of_mem
-- name    : GlobalTheory.SerSys.LabLoc.actK_one_of_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T06:03:46.135056+00:00
-- url     : https://prove2.me/theorems/4f107f02-a000-5b9d-aa73-8aaaec4ddbce
-- title:
--   Lab Loc: act K one of mem
-- statement:
--   The Lab Loc construction uses the act K one of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/NeZeroOfMemRoots.lean#L52-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/NeZeroOfMemRoots.lean#L52-L65

import Mathlib
import Definitions.hex_c4.hex_48.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DetCharacterMemPrincipalCongruenceFixedVectors
import Definitions.hex_15.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NeZeroOfMemRoots
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.GLq GlobalTheory.GLp GlobalTheory.SerSys
noncomputable section
open GlobalTheory GlobalTheory.SerSys GlobalTheory.SerSys.LabLoc
open scoped Classical
variable {g : ℕ} [Fact g.Prime]

theorem GlobalTheory.SerSys.LabLoc.actK_one_of_mem {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (GL (Fin n) ℚ_[g]) V) {v : V} (hv : v ∈ fixK1 ρ) : actK ρ 1 v = v := by sorry
