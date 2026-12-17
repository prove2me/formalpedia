-- Prove2me | Theorems.hex_58.hex_3c.Thm_GlobalTheory_ShFam_Cell_InCell_exists_lowInv
-- name    : GlobalTheory.ShFam.Cell.InCell.exists_lowInv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T13:07:32.680998+00:00
-- url     : https://prove2.me/theorems/583caa5b-b647-5f6c-934e-3e4e055330b6
-- title:
--   In Cell: exists low Inv
-- statement:
--   The In Cell construction uses the exists low Inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EigenFrameWeylPermutation.lean#L36-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EigenFrameWeylPermutation.lean#L36-L52

import Mathlib
import Definitions.hex_25.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerGeoHom
import Definitions.hex_8b.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrameIn
import Definitions.hex_a1.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitDetOfIsLowInv
import Definitions.hex_59.hex_01.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DualGramInterpGram
import Definitions.hex_fa.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenFrameWeylPermutation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Limits NumberField TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ShFam
open scoped CategoryTheory.MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.Cell
variable {R : Type} [CommRing R] {m : ℕ}

theorem GlobalTheory.ShFam.Cell.InCell.exists_lowInv {A A' : Matrix (Fin m) (Fin m) R} {w : Equiv.Perm (Fin m)} {a : Above m → R}
    (h : InCell A w a) (h' : InCell A' w a) : ∃ M, IsLowInv M ∧ A' = M * A := by sorry
