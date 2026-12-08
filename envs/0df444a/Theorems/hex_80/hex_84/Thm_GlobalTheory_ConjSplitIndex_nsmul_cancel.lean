-- Prove2me | Theorems.hex_80.hex_84.Thm_GlobalTheory_ConjSplitIndex_nsmul_cancel
-- name    : GlobalTheory.ConjSplitIndex.nsmul_cancel
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T02:23:35.296126+00:00
-- url     : https://prove2.me/theorems/808446ad-09af-54bc-923d-d696f81e7236
-- title:
--   Conj Split Index: nsmul cancel
-- statement:
--   The Conj Split Index construction uses the nsmul cancel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLatticeIsometryConjPointSplitUpToIndex.lean#L19-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLatticeIsometryConjPointSplitUpToIndex.lean#L19-L24

import Mathlib
import Definitions.hex_54.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_PermutesRefl
import Definitions.hex_da.hex_a3.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnFree
import Definitions.hex_57.hex_35.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ConjugationActsOnCmTorsionByMultiplication
import Definitions.hex_65.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CyclotomicCharacterEqCmMultiplierNorm
import Definitions.hex_cf.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsometryOfConjugateSplitPoint
import Definitions.hex_db.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsLatticeLinearMapConjugateSplitPoint
import Definitions.hex_3a.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLatticeIsometryConjPointSplitUpToIndex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.PureType GlobalTheory.CompRat
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.ConjSplitIndex
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}

theorem GlobalTheory.ConjSplitIndex.nsmul_cancel {D : Datum H} {g : ℕ} {ty : Fin g → (E →+* ℂ)} {P : D.La →+ (Fin g → ℂ)}
    (hP : IsPeriod D ty P) {N : ℕ} (hN : 0 < N) {u u' : D.La} (h : N • u = N • u') : u = u' := by sorry
