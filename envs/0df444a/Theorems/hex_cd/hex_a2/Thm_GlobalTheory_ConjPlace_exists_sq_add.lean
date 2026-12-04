-- Prove2me | Theorems.hex_cd.hex_a2.Thm_GlobalTheory_ConjPlace_exists_sq_add
-- name    : GlobalTheory.ConjPlace.exists_sq_add
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:18:02.716807+00:00
-- url     : https://prove2.me/theorems/cda259a0-e1a7-52ee-9e35-f7d9028523c0
-- title:
--   Conj Place: exists sq add
-- statement:
--   The Conj Place construction uses the exists sq add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ConjugateEmbeddingsInduceDifferentPrimesSplit.lean#L29-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ConjugateEmbeddingsInduceDifferentPrimesSplit.lean#L29-L44

import Mathlib
import Definitions.hex_df.hex_85.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_BaseEx
import Definitions.hex_a2.hex_88.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ConjugateEmbeddingsInduceDifferentPrimesSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Classical Formalism.MainNotions Formalism.L2.Ker
noncomputable section
open GlobalTheory GlobalTheory.ConjPlace

theorem GlobalTheory.ConjPlace.exists_sq_add (q : ℕ) [Fact q.Prime] (d : ℕ) (h : jacobiSym (-(d : ℤ)) q = 1) :
    ¬ (q : ℤ) ∣ d ∧ ∃ t : ℤ, (q : ℤ) ∣ t ^ 2 + d := by sorry
