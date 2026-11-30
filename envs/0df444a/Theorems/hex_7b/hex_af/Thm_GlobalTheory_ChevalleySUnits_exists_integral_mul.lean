-- Prove2me | Theorems.hex_7b.hex_af.Thm_GlobalTheory_ChevalleySUnits_exists_integral_mul
-- name    : GlobalTheory.ChevalleySUnits.exists_integral_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:44:01.961701+00:00
-- url     : https://prove2.me/theorems/7baf1a85-a76d-5f3c-ab1d-90e0a93efba5
-- title:
--   Chevalley SUnits: exists integral mul
-- statement:
--   The Chevalley SUnits construction uses the exists integral mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsKummerField.lean#L76-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsKummerField.lean#L76-L114

import Mathlib
import Definitions.hex_8f.hex_e2.Def_Formalism_LocalToGlobal_UnitaryNorms_IsUnitaryNormOf
import Definitions.hex_f1.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChevalleyUnits
import Definitions.hex_8f.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowDescentCyclotomic
import Definitions.hex_76.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsFrobFixesRootOfOneModPlace
import Definitions.hex_a6.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SUnitsNumberFieldFg
import Definitions.hex_b2.hex_79.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsKummerField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Polynomial Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory GlobalTheory.ChevalleySUnits

theorem GlobalTheory.ChevalleySUnits.exists_integral_mul {E : Type} [Field E] [NumberField E] (t : HeightOneSpectrum (𝓞 E)) (x : E)
    (hx : t.valuation E (x - 1) < 1) (M : ℕ) (hM : 0 < M) :
    ∃ (d : E) (z : 𝓞 E), d ≠ 0 ∧ (z : E) = d ^ M * x ∧ z - 1 ∈ t.asIdeal := by sorry
