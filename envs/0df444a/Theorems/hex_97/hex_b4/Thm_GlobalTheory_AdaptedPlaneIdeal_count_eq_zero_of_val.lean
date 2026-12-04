-- Prove2me | Theorems.hex_97.hex_b4.Thm_GlobalTheory_AdaptedPlaneIdeal_count_eq_zero_of_val
-- name    : GlobalTheory.AdaptedPlaneIdeal.count_eq_zero_of_val
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:45:52.989953+00:00
-- url     : https://prove2.me/theorems/97b49f3a-be4e-533e-8e8e-bac50ee9cd15
-- title:
--   Adapted Plane Ideal: count eq zero of val
-- statement:
--   The Adapted Plane Ideal construction uses the count eq zero of val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlaneHermitianIdealCoprime.lean#L13-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlaneHermitianIdealCoprime.lean#L13-L48

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Definitions.hex_28.hex_99.Def_ReciprocityTheory_NeutralLocalFields_LocalFieldComparison_HCFFromRecipA
import Definitions.hex_0a.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneHermitianIdealCoprime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped nonZeroDivisors Matrix TensorProduct
open GlobalTheory GlobalTheory.AdaptedPlaneIdeal

theorem GlobalTheory.AdaptedPlaneIdeal.count_eq_zero_of_val {E : Type} [Field E] [NumberField E] (w : HeightOneSpectrum (𝓞 E))
    {I : FractionalIdeal (𝓞 E)⁰ E} (hI : I ≠ 0) (h1 : ∀ s ∈ I, w.valuation E s ≤ 1)
    (h2 : ∃ s ∈ I, w.valuation E s = 1) : FractionalIdeal.count E w I = 0 := by sorry
