-- Prove2me | Theorems.hex_b0.hex_28.Thm_GlobalTheory_T_finiteAdelicUnitary_eq_mul_trivOutside_place_and_at_place
-- name    : GlobalTheory.T.finiteAdelicUnitary_eq_mul_trivOutside_place_and_at_place
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T02:50:43.661336+00:00
-- url     : https://prove2.me/theorems/b0280cea-4d73-5f9d-8885-ae3ae949ff6e
-- title:
--   T: finite Adelic Unitary eq mul triv Outside place and at place
-- statement:
--   The T construction uses the finite Adelic Unitary eq mul triv Outside place and at place property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FiniteAdelicUnitaryEqMulTrivOutsidePlaceAndAtPlaStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FiniteAdelicUnitaryEqMulTrivOutsidePlaceAndAtPlaStatement.lean#L11-L12

import Mathlib
import Definitions.hex_a5.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteAdelicUnitaryEqMulTrivOutsidePlaceAndAtPla
import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_2d.hex_35.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CommuteOfTrivOutside
import Definitions.hex_a7.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemMaxCompactOfTrivOutsideLocalIntegral
import Definitions.hex_52.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteInertHeckeSupportCosets
import Definitions.hex_ab.hex_22.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteAdelicUnitaryEqMulTrivOutsidePlaceAndAtPlaStatement
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting GlobalTheory.RowTie GlobalTheory.SplitRead GlobalTheory.NPin
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.finiteAdelicUnitary_eq_mul_trivOutside_place_and_at_place : ∀ (L : Type) [Field L] [NumberField L] [IsCMField L] (n : ℕ) (v : HeightOneSpectrum (𝓞 (maximalRealSubfield L))) (g : GAf L n), ∃ x y : GAf L n, TrivOutside {v} x ∧ TrivOutside {v}ᶜ y ∧ g = x * y := by sorry
