-- Prove2me | Theorems.hex_77.hex_dd.Thm_GlobalTheory_SerSys_LabLoc_ne_zero_of_mem_roots
-- name    : GlobalTheory.SerSys.LabLoc.ne_zero_of_mem_roots
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T14:17:15.508496+00:00
-- url     : https://prove2.me/theorems/77ddd26c-ae38-57fb-91f0-0c65d92e23c3
-- title:
--   Lab Loc: ne zero of mem roots
-- statement:
--   The Lab Loc construction uses the ne zero of mem roots property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/NeZeroOfMemRoots.lean#L20-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/NeZeroOfMemRoots.lean#L20-L26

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

theorem GlobalTheory.SerSys.LabLoc.ne_zero_of_mem_roots {f : (ZMod g)[X]} (h0 : f.coeff 0 ≠ 0) {x : Formalism.CyclotomicNorms.Fbar g}
    (hx : x ∈ Formalism.CyclotomicNorms.rootsBar f) : x ≠ 0 := by sorry
