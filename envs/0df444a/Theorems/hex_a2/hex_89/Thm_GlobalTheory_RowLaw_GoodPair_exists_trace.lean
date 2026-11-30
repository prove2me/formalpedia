-- Prove2me | Theorems.hex_a2.hex_89.Thm_GlobalTheory_RowLaw_GoodPair_exists_trace
-- name    : GlobalTheory.RowLaw.GoodPair.exists_trace
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T05:58:26.303145+00:00
-- url     : https://prove2.me/theorems/a2891617-d6f2-57a7-967d-c525d9a1b495
-- title:
--   Good Pair: exists trace
-- statement:
--   The Good Pair construction uses the exists trace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/GoodCurvesPairingMemMaxIdeal.lean#L527-L560
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/GoodCurvesPairingMemMaxIdeal.lean#L527-L560

import Mathlib
import Definitions.hex_e9.hex_da.Def_Formalism_LocalToGlobal_CharacterGerms_NondegenerateCharts
import Definitions.hex_12.hex_2c.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieSelf
import Definitions.hex_5a.hex_ea.Def_Formalism_LocalToGlobal_CharacterGerms_BlockAdmissibleChart
import Definitions.hex_78.hex_07.Def_Formalism_LocalToGlobal_CharacterGerms_NegMem
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_27.hex_49.Def_Development_AbelianVarietyTheory_Definitions_TeichmullerDepth_HasTeich
import Definitions.hex_a9.hex_79.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_AddCurveStableOfIntegralGaugedFormalGroupLaw
import Definitions.hex_b0.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_AdjointEndPairMemGaugedCurveLogarithms
import Definitions.hex_5f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_FrobeniusMemTypicalCurveSet
import Definitions.hex_c1.hex_61.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_IntSOfMulEqOne
import Definitions.hex_6b.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_GoodCurvesPairingMemMaxIdeal
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism.IncomingBounds Formalism.L2.FormalSeriesBounds GlobalTheory.RowLaw GlobalTheory.RowLaw.CvEnd GlobalTheory.RowVal MvPowerSeries
open GlobalTheory GlobalTheory.RowLaw GlobalTheory.RowLaw.GoodPair
variable {C : Type} [Field C]
variable {V : VF C} {d : ℕ} {I : Fin 2 → Type} [∀ g, Fintype (I g)] {κ : Type} [Fintype κ] {X : RawChart C d I κ}

theorem GlobalTheory.RowLaw.GoodPair.exists_trace [CharZero C] (H : RLaw X V) {ζ : C} (hζ : V.Ge 0 ζ) (k : Fin 2) (n : ℕ)
    {a b : κ → MvPowerSeries (Fin 2) C}
    (ha : ∀ i, constantCoeff (a i) = 0) (hb : ∀ i, constantCoeff (b i) = 0)
    (hai : ∀ i, IntS V (a i)) (hbi : ∀ i, IntS V (b i)) (hbk : ∀ z i, rescale (sc k z) (b i) = b i) :
    ∃ S : κ → MvPowerSeries (Fin 2) C, (∀ i, constantCoeff (S i) = 0) ∧
      (∀ i, subst S (X.lg i) = ∑ j ∈ Finset.range n, rescale (sc k (ζ ^ j)) (subst a (X.lg i))) ∧
      ∑ j ∈ Finset.range n, rescale (sc k (ζ ^ j)) (hAt X a b) - hAt X b S ∈ logInt V (Fin 2) ∧
      ∑ j ∈ Finset.range n, rescale (sc k (ζ ^ j)) (hAt X b a) - hAt X b S ∈ logInt V (Fin 2) := by sorry
