-- Prove2me | Theorems.hex_78.hex_b7.Thm_GlobalTheory_LevelCompare_red_hatForm
-- name    : GlobalTheory.LevelCompare.red_hatForm
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T13:52:23.704691+00:00
-- url     : https://prove2.me/theorems/78b77791-6194-59f1-9701-487a61147c34
-- title:
--   Level Compare: red hat Form
-- statement:
--   The Level Compare construction uses the red hat Form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/SimilitudesCorrespond.lean#L174-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/SimilitudesCorrespond.lean#L174-L180

import Mathlib
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_ee.hex_5e.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_RelativeGroupHatForm
import Definitions.hex_e5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabCancel
import Definitions.hex_91.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFormEqOne
import Definitions.hex_36.hex_49.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsReducedIsNormalSchemeIsLocallyNoetherianOfSmoo
import Definitions.hex_a3.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjPull
import Definitions.hex_d5.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SimilitudesCorrespond
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.IndefiniteRowSideFullHecke.RelativeGroupHatForm
open scoped TensorProduct
open GlobalTheory GlobalTheory.LevelCompare
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}

theorem GlobalTheory.LevelCompare.red_hatForm {n : ℕ+} {x y : Lhat D} {a b : D.La} (hx : x - 1 ⊗ₜ a ∈ mulSub D n)
    (hy : y - 1 ⊗ₜ b ∈ mulSub D n) : Zhat.red n (hatForm D x y) = (D.EF a b : ℤ) := by sorry
