-- Prove2me | Theorems.hex_c7.hex_79.Thm_GlobalTheory_Ord2_norm_natPrime_pow
-- name    : GlobalTheory.Ord2.norm_natPrime_pow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T12:15:37.086458+00:00
-- url     : https://prove2.me/theorems/c7799b5a-cb04-5c6d-9b97-c7be6160f6a4
-- title:
--   Ord2: norm nat Prime pow
-- statement:
--   The Ord2 construction uses the norm nat Prime pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GaloisHomZlLipschitzOfKerLeLinearGroup.lean#L12-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GaloisHomZlLipschitzOfKerLeLinearGroup.lean#L12-L16

import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_41.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicHomSmallOnDeepCongruenceSubgroupsStatement
import Definitions.hex_a1.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPrimePowMulDeepCongruenceLevelStatement
import Definitions.hex_17.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LipschitzPadicHomOfContractionPerLevelStatement
import Definitions.hex_89.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisHomZlLipschitzOfKerLeLinearGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
open GlobalTheory GlobalTheory.Ord2

theorem GlobalTheory.Ord2.norm_natPrime_pow (l : ℕ) [Fact l.Prime] (m : ℕ) : ‖((l : ℕ) : Qbar l) ^ m‖ = ((l : ℝ)⁻¹) ^ m := by sorry
