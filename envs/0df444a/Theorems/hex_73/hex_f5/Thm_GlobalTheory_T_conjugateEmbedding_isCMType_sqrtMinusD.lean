-- Prove2me | Theorems.hex_73.hex_f5.Thm_GlobalTheory_T_conjugateEmbedding_isCMType_sqrtMinusD
-- name    : GlobalTheory.T.conjugateEmbedding_isCMType_sqrtMinusD
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T02:19:40.656881+00:00
-- url     : https://prove2.me/theorems/73f5bd4a-397c-5e46-b832-1ff958e9a01b
-- title:
--   T: conjugate Embedding is CMType sqrt Minus D
-- statement:
--   The T construction uses the conjugate Embedding is CMType sqrt Minus D property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ConjugateEmbeddingIsCMTypeSqrtMinusDStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ConjugateEmbeddingIsCMTypeSqrtMinusDStatement.lean#L6-L7

import Mathlib
import Definitions.hex_7e.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjugateEmbeddingIsCMTypeSqrtMinusD
import Definitions.hex_57.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsAuxiliaryHeckeCharacter
import Definitions.hex_e5.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjugateEmbeddingIsCMTypeSqrtMinusDStatement
import Theorems.hex_55.hex_e3.Thm_Formalism_L2_Host_Frame_sqrtMinusD

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.Gal Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.MainNotions Formalism.FrobeniusOrbits Formalism.L2.Host GlobalTheory.CMVal GlobalTheory.ToricDenom GlobalTheory.LamTie
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.conjugateEmbedding_isCMType_sqrtMinusD : ∀ (R : Ranks) (H : Formalism.BasicNotions.Host R), IsCMType (phi H) ∧ ∀ g g', phi H g H.sqrtMinusD = phi H g' H.sqrtMinusD := by sorry
