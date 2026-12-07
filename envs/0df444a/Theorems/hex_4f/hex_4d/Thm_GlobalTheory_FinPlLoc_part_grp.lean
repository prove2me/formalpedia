-- Prove2me | Theorems.hex_4f.hex_4d.Thm_GlobalTheory_FinPlLoc_part_grp
-- name    : GlobalTheory.FinPlLoc.part_grp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T21:00:03.259779+00:00
-- url     : https://prove2.me/theorems/4f4da171-f6b5-57b3-8827-f3b6b05035e8
-- title:
--   Fin Pl Loc: part grp
-- statement:
--   The Fin Pl Loc construction uses the part grp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/AdelicPointComponentsAtPlacesLatticesVacua.lean#L271-L297
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/AdelicPointComponentsAtPlacesLatticesVacua.lean#L271-L297

import Mathlib
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_d7.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicPointComponentsAtPlacesLatticesVacua
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl
noncomputable section
open IsDedekindDomain NumberField
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
open GlobalTheory GlobalTheory.FinPlLoc
variable {D : D7}

theorem GlobalTheory.FinPlLoc.part_grp (P : Pl D → Prop) (S : HSp D) :
    (∀ h : GA D S, ∃ x ∈ grpAt S P, ∃ y ∈ grpOff S P, h = x * y) ∧
      (∀ x ∈ grpAt S P, ∀ y ∈ grpOff S P, x * y = y * x) ∧ grpAt S P ⊓ grpOff S P = ⊥ := by sorry
