-- Prove2me | Theorems.hex_68.hex_8d.Thm_GlobalTheory_HeckeGal_exists_abMap_of_algEquiv
-- name    : GlobalTheory.HeckeGal.exists_abMap_of_algEquiv
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:59:21.898139+00:00
-- url     : https://prove2.me/theorems/688daad1-f391-5dc2-a626-176d051b2a53
-- title:
--   Hecke Gal: exists ab Map of alg Equiv
-- statement:
--   The Hecke Gal construction uses the exists ab Map of alg Equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsContinuousBijectiveAbelianizationOfAlgEqui.lean#L43-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsContinuousBijectiveAbelianizationOfAlgEqui.lean#L43-L62

import Mathlib
import Definitions.hex_6f.hex_69.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsTransport
import Definitions.hex_5d.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsEqOfNatCastMulMem_7c3df9e4aa44986b
import Definitions.hex_2f.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousOfForallExistsFix
import Definitions.hex_d0.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsContinuousBijectiveAbelianizationOfAlgEqui
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.LatVal Neutral.B1
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.HeckeGal

theorem GlobalTheory.HeckeGal.exists_abMap_of_algEquiv : ∀ {K : Type} [Field K] [NumberField K] {Ω : Type} [Field Ω] [Algebra K Ω]
    (e : Ω ≃ₐ[K] AlgebraicClosure K), ∃ φ : GlobalTheory.HeckeGal.Gab K Ω →* Field.absoluteGaloisGroupAbelianization K,
      Continuous φ ∧ Function.Bijective φ ∧
      ∀ σ : Formalism.ConjugateSelfDual.G K Ω, φ (GlobalTheory.HeckeGal.toAb K Ω σ) = Neutral.B1.toAb K ((e.symm.trans σ).trans e) := by sorry
