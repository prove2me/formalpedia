-- Prove2me | Theorems.hex_b7.hex_a1.Thm_GlobalTheory_FinPlLoc_mem_congGrp
-- name    : GlobalTheory.FinPlLoc.mem_congGrp
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-07T21:00:01.5074+00:00
-- url     : https://prove2.me/theorems/b7a16a06-dbb1-53a3-811e-4588fc5ed6d8
-- title:
--   Fin Pl Loc: mem cong Grp
-- statement:
--   The Fin Pl Loc construction uses the mem cong Grp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/AdelicPointComponentsAtPlacesLatticesVacua.lean#L217-L223
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/AdelicPointComponentsAtPlacesLatticesVacua.lean#L217-L223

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

theorem GlobalTheory.FinPlLoc.mem_congGrp {V : HSp D} (I : Ideal (AE D)) (x : GA D V) :
    x ∈ congGrp V I ↔ ∀ i j, mt V x i j - (1 : Matrix (Fin V.rank) (Fin V.rank) (AE D)) i j ∈ I := by sorry
