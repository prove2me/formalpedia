-- Prove2me | Theorems.hex_c7.hex_ec.Thm_GlobalTheory_Cusp_WittIdx_finrank_add_finrank_perp
-- name    : GlobalTheory.Cusp.WittIdx.finrank_add_finrank_perp
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T10:29:33.086665+00:00
-- url     : https://prove2.me/theorems/c7ec2c7f-382e-5c02-a016-ab9841b5e1ed
-- title:
--   Witt Idx: finrank add finrank perp
-- statement:
--   The Witt Idx construction uses the finrank add finrank perp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/WittIndexAddOfIsWittLower.lean#L68-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/WittIndexAddOfIsWittLower.lean#L68-L72

import Mathlib
import Definitions.hex_32.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemL2OfBoundedContinuousInvariant
import Definitions.hex_1b.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_WittIndexAddOfIsWittLower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory GlobalTheory.AutomorphicL2Unitary GlobalTheory.Mem.Th GlobalTheory.Cusp
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (perp)
open Module
open GlobalTheory GlobalTheory.Cusp GlobalTheory.Cusp.WittIdx
variable {E : Type} [Field E] [NumberField E] [StarRing E] {V : Formalism.BasicNotions.HSpace E}

theorem GlobalTheory.Cusp.WittIdx.finrank_add_finrank_perp (A : Submodule E V.V) : finrank E A + finrank E (perp V A) = V.rank := by sorry
