-- Prove2me | Theorems.hex_a4.hex_7f.Thm_GlobalTheory_DecInertia_valuation_lt_one_iff_norm
-- name    : GlobalTheory.DecInertia.valuation_lt_one_iff_norm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T22:44:15.756467+00:00
-- url     : https://prove2.me/theorems/a47fe1cd-ab98-5c54-8170-05687f656fd6
-- title:
--   Dec Inertia: valuation lt one iff norm
-- statement:
--   The Dec Inertia construction uses the valuation lt one iff norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LocalInertiaIffMemPlaceInertia.lean#L12-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LocalInertiaIffMemPlaceInertia.lean#L12-L20

import Mathlib
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_54.hex_2b.Def_ReciprocityTheory_Hypotheses_GalCohDefs
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_9d.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalAdjoinRange
import Definitions.hex_f5.hex_08.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalInertiaIffMemPlaceInertia
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
noncomputable section
open GlobalTheory GlobalTheory.DecInertia

theorem GlobalTheory.DecInertia.valuation_lt_one_iff_norm {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] {A : ValuationSubring Ω}
    {j : Ω →+* PadicAlgCl p} (hj : ∀ x, x ∈ A ↔ ‖j x‖ ≤ 1) (x : Ω) :
    A.valuation x < 1 ↔ ‖j x‖ < 1 := by sorry
