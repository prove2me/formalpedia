-- Prove2me | Theorems.hex_c9.hex_dd.Thm_GlobalTheory_FinPlLoc_exists_gens
-- name    : GlobalTheory.FinPlLoc.exists_gens
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-07T21:00:01.499689+00:00
-- url     : https://prove2.me/theorems/c9dd633f-0a41-54dd-a2ce-f6b83c515abe
-- title:
--   Fin Pl Loc: exists gens
-- statement:
--   The Fin Pl Loc construction uses the exists gens property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/AdelicPointComponentsAtPlacesLatticesVacua.lean#L337-L347
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/AdelicPointComponentsAtPlacesLatticesVacua.lean#L337-L347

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

theorem GlobalTheory.FinPlLoc.exists_gens {S : HSp D} (L : Lat S) (hL : L.FG) : ∃ (t : ℕ) (g : Fin t → Fin S.rank → D.host.E),
    (∀ k, g k ∈ L) ∧ ∀ x ∈ L, ∃ c : Fin t → ℤ, x = ∑ k, c k • g k := by sorry
