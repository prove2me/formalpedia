-- Prove2me | Theorems.hex_d2.hex_85.Thm_GlobalTheory_ExportCompare_vK_eq
-- name    : GlobalTheory.ExportCompare.vK_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T23:20:36.820909+00:00
-- url     : https://prove2.me/theorems/d285abd4-9b18-4bee-b722-5a723b1abe62
-- title:
--   Export Compare: v K eq
-- statement:
--   The Export Compare construction uses the v K eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GoodPartMemBasisSeries.lean#L31-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GoodPartMemBasisSeries.lean#L31-L50

import Mathlib
import Definitions.hex_6c.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_IntegralHeckeForms
import Definitions.hex_c9.hex_89.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_ToricLatticeDenominators
import Definitions.hex_e5.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthCommensurableSpanSpanOfDetNeZero
import Definitions.hex_0d.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GoodPartMemBasisSeries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction.Gen
open scoped TensorProduct
open GlobalTheory GlobalTheory.ExportCompare
open GlobalTheory.IndefiniteRowSideFullHecke
variable {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

theorem GlobalTheory.ExportCompare.vK_eq (l : ℕ) (x : FractionRing R) (hx : x ≠ 0) :
    vK R l x = (WithZero.log (Ring.ordFrac R x) : ℤ) /
      ((IsDiscreteValuationRing.addVal R (l : R)).toNat : ℝ) := by sorry
