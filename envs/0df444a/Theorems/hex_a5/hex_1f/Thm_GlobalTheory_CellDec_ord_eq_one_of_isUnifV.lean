-- Prove2me | Theorems.hex_a5.hex_1f.Thm_GlobalTheory_CellDec_ord_eq_one_of_isUnifV
-- name    : GlobalTheory.CellDec.ord_eq_one_of_isUnifV
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T18:16:45.693126+00:00
-- url     : https://prove2.me/theorems/a51f4f21-accc-5640-b9ef-5bd0aeae1799
-- title:
--   Cell Dec: ord eq one of is Unif V
-- statement:
--   The Cell Dec construction uses the ord eq one of is Unif V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AdelicIwasawaDecompositionOffFinset.lean#L139-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AdelicIwasawaDecompositionOffFinset.lean#L139-L143

import Mathlib
import Definitions.hex_3d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdelicUnitriangularMulMemUnipotentTimesIntegral
import Definitions.hex_a8.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IwasawaCellDecomposition
import Definitions.hex_16.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeDEqSumOfAgree
import Definitions.hex_7c.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFixedIff
import Definitions.hex_25.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyDefiniteUnitaryLocalPointMemMaxCompact
import Definitions.hex_f6.hex_af.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdelicIwasawaDecompositionOffFinset
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.UG GlobalTheory.CuspRep MeasureTheory
open scoped ENNReal
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.CellDec
open Filter
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField

theorem GlobalTheory.CellDec.ord_eq_one_of_isUnifV {v : HeightOneSpectrum (𝓞 E)} {π : (v.adicCompletion E)ˣ} (h : IsUnifV E v (π : v.adicCompletion E)) :
    GlobalTheory.SmGL.ord (v.adicCompletion E) π = 1 := by sorry
