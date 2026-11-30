-- Prove2me | Theorems.hex_92.hex_fd.Thm_GlobalTheory_HeckeGal_continuous_galHom_of_fix
-- name    : GlobalTheory.HeckeGal.continuous_galHom_of_fix
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:43:01.723047+00:00
-- url     : https://prove2.me/theorems/92fdd662-d486-5f7a-a0f6-da974e5c7d0a
-- title:
--   Hecke Gal: continuous gal Hom of fix
-- statement:
--   The Hecke Gal construction uses the continuous gal Hom of fix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsContinuousBijectiveAbelianizationOfAlgEqui.lean#L10-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsContinuousBijectiveAbelianizationOfAlgEqui.lean#L10-L19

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

theorem GlobalTheory.HeckeGal.continuous_galHom_of_fix {k F k' F' : Type*} [Field k] [Field F] [Algebra k F] [Field k'] [Field F']
    [Algebra k' F'] [Algebra.IsIntegral k F] (φ : (F ≃ₐ[k] F) →* (F' ≃ₐ[k'] F'))
    (h : ∀ y : F', ∃ x : F, ∀ σ : F ≃ₐ[k] F, σ x = x → φ σ y = y) : Continuous φ := by sorry
