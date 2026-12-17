-- Prove2me | Theorems.hex_60.hex_e5.Thm_GlobalTheory_ShFam_Cell_IsLowInv_of_mul_eq_one
-- name    : GlobalTheory.ShFam.Cell.IsLowInv.of_mul_eq_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T13:18:11.0508+00:00
-- url     : https://prove2.me/theorems/60e5ece6-b370-5c53-8325-193405dc99d8
-- title:
--   Is Low Inv: of mul eq one
-- statement:
--   The Is Low Inv construction uses the of mul eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EigenFrameWeylPermutation.lean#L24-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EigenFrameWeylPermutation.lean#L24-L34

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

theorem GlobalTheory.ShFam.Cell.IsLowInv.of_mul_eq_one {N L : Matrix (Fin m) (Fin m) R} (hL : IsLowInv L) (hN : ∀ i j, i < j → N i j = 0)
    (h : N * L = 1) : IsLowInv N := by sorry
