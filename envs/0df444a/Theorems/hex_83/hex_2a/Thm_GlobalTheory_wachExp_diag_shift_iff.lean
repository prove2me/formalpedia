-- Prove2me | Theorems.hex_83.hex_2a.Thm_GlobalTheory_wachExp_diag_shift_iff
-- name    : GlobalTheory.wachExp_diag_shift_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T13:31:33.82408+00:00
-- url     : https://prove2.me/theorems/832a3f16-64f8-52f1-a54d-453b5298ac3b
-- title:
--   Global Theory: wach Exp diag shift iff
-- statement:
--   The Global Theory construction uses the wach Exp diag shift iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachShiftMemOfExpansions.lean#L32-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachShiftMemOfExpansions.lean#L32-L56

import Mathlib
import Definitions.hex_4b.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantLattices
import Definitions.hex_e5.hex_c8.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExpRules
import Definitions.hex_b9.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingInputs
import Definitions.hex_b3.hex_8a.Def_Formalism_SharpRestriction_LevelLetterCocycles_RToolModDStab
import Definitions.hex_c7.hex_8c.Def_Formalism_SharpRestriction_LevelLetterCocycles_SemisimpleLetterIffForallMem
import Definitions.hex_43.hex_b6.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsPrimOfGood
import Definitions.hex_c8.hex_3e.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusIterateUniformizerUnitProducts
import Definitions.hex_9e.hex_b5.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalizationQuotientSeparatedDvd
import Definitions.hex_81.hex_36.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_SmulSAddLeft
import Definitions.hex_66.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiltLaurentProdPreserves
import Definitions.hex_b0.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachShiftMemOfExpansions
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open GlobalTheory
open TensorProduct Formalism.MainNotions.RamifiedCoefficientChains.Sh Formalism.MainNotions.N.Pv.LocalLengthBound.Ser Formalism.MainNotions.RamifiedCoefficientChains.S9.ExtensionLemmaAlt
open Formalism.MainNotions.CrystallineLiftingInputs (DL)
open Formalism.MainNotions.LiftingTheory (qp)
open Formalism.MainNotions.WachCoordinates (FilLev)
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}

theorem GlobalTheory.wachExp_diag_shift_iff {M : Type} [AddCommGroup M] [Module LL M] {Fl : ℤ → Submodule LL M}
    (hF : Antitone Fl) {m : ℤ} {d : ℤ → M} (hd : ∀ k < m, d k = 0) (u : PowerSeries LL)
    (hu : IsUnit u) (y : ℕ) :
    (∀ k, conv ((u * PowerSeries.X) ^ y) d k ∈ Fl (-k)) ↔ ∀ k, d k ∈ Fl (-k - y) := by sorry
