-- Prove2me | Theorems.hex_99.hex_66.Thm_GlobalTheory_NeatUni_monomial
-- name    : GlobalTheory.NeatUni.monomial
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T11:29:23.600133+00:00
-- url     : https://prove2.me/theorems/99664186-00d1-57b9-b48e-8c2332c58941
-- title:
--   Neat Uni: monomial
-- statement:
--   The Neat Uni construction uses the monomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsClassTrivialStabiliserAtTypePlace.lean#L78-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsClassTrivialStabiliserAtTypePlace.lean#L78-L108

import Mathlib
import Definitions.hex_6b.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ReadsHecke
import Definitions.hex_60.hex_11.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitPlaceHeckeOperatorScalarOnSpherical
import Definitions.hex_7b.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteRationalConjMemBoundedCompact
import Definitions.hex_15.hex_2e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GSplit
import Definitions.hex_f0.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsClassTrivialStabiliserAtTypePlace
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_c8.hex_a4.Thm_Formalism_MainNotions_PlaneGram_TwistData_Good_monomial

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NeatUni
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.L2 Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut NumberField IsDedekindDomain
open Formalism.AUTREP (GAf)
open scoped TensorProduct
variable {L : Type} [Field L] [NumberField L] [IsCMField L]
local notation3 "L⁺" => NumberField.maximalRealSubfield L

theorem GlobalTheory.NeatUni.monomial {n : ℕ} {g : GL (Fin n) L} (hg : g ∈ GQ0 L n)
    (hint : ∀ i j, IsIntegral ℤ ((g : Matrix (Fin n) (Fin n) L) i j)) (i : Fin n) :
    ∃ j, IsOfFinOrder ((g : Matrix (Fin n) (Fin n) L) i j) ∧ ∀ k, k ≠ j → (g : Matrix (Fin n) (Fin n) L) i k = 0 := by sorry
