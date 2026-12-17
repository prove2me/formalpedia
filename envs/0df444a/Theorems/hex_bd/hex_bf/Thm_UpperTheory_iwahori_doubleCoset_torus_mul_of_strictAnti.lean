-- Prove2me | Theorems.hex_bd.hex_bf.Thm_UpperTheory_iwahori_doubleCoset_torus_mul_of_strictAnti
-- name    : UpperTheory.iwahori_doubleCoset_torus_mul_of_strictAnti
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:38:31.218482+00:00
-- url     : https://prove2.me/theorems/bdbf20bc-6920-5c98-8b57-9b1d4ef63d4a
-- title:
--   Upper Theory: iwahori double Coset torus mul of strict Anti
-- statement:
--   The Upper Theory construction uses the iwahori double Coset torus mul of strict Anti property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IwahoriCommensurability/IwahoriDoubleCosetTorusMulOfStrictAnti.lean#L63-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IwahoriCommensurability/IwahoriDoubleCosetTorusMulOfStrictAnti.lean#L63-L83

import Mathlib
import Definitions.hex_3a.hex_cc.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ScalarCommutation_AuxiliaryPrimeFunction
import Definitions.hex_ed.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriDoubleCosetTorusNilpotent
import Definitions.hex_af.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriGlCasselmanDatum
import Definitions.hex_c6.hex_68.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAddCharConductorMaxIdeal
import Definitions.hex_ac.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeedOrbKVanish
import Definitions.hex_58.hex_2f.Def_Development_AutomorphicArithmetic_IwahoriCommensurability_IwahoriDoubleCosetTorusMulOfStrictAnti
import Theorems.hex_9d.hex_89.Thm_GlobalTheory_GLm_ParCoset_doubleCoset
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.UG

theorem UpperTheory.iwahori_doubleCoset_torus_mul_of_strictAnti :
    ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ) (ϖ : kˣ), ValuativeRel.valuation k (ϖ : k) = ValuativeRel.uniformizer k → ∀ ν : Fin n → ℤ, StrictAnti ν → ∀ m : ℕ, ∀ a ∈ DoubleCoset.doubleCoset (GlobalTheory.GLDoubling.torusElt k (Fin n) ϖ ν) (GlobalTheory.SmGL.iwahori k (Fin n) : Set (GL (Fin n) k)) (GlobalTheory.SmGL.iwahori k (Fin n)), ∀ b ∈ DoubleCoset.doubleCoset (GlobalTheory.GLDoubling.torusElt k (Fin n) ϖ ν ^ m) (GlobalTheory.SmGL.iwahori k (Fin n) : Set (GL (Fin n) k)) (GlobalTheory.SmGL.iwahori k (Fin n)), a * b ∈ DoubleCoset.doubleCoset (GlobalTheory.GLDoubling.torusElt k (Fin n) ϖ ν ^ (m + 1)) (GlobalTheory.SmGL.iwahori k (Fin n) : Set (GL (Fin n) k)) (GlobalTheory.SmGL.iwahori k (Fin n)) := by sorry
