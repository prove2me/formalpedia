-- Prove2me | Theorems.hex_91.hex_ce.Thm_UpperTheory_V_AlgebraTools_coi_conj_single
-- name    : UpperTheory.V.AlgebraTools.coi_conj_single
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:07:49.714374+00:00
-- url     : https://prove2.me/theorems/91ce6106-cb7a-40b3-b832-a84a7707d9d6
-- title:
--   Algebra Tools: coi conj single
-- statement:
--   The Algebra Tools construction uses the coi conj single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/CoiConjSingle.lean#L27-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/CoiConjSingle.lean#L27-L62

import Mathlib
import Definitions.hex_08.hex_74.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CoiConjSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Matrix IsLocalRing TensorProduct

theorem UpperTheory.V.AlgebraTools.coi_conj_single :
    ∀ {R : Type} [CommRing R] [IsLocalRing R] {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → Matrix ι ι R), CompleteOrthogonalIdempotents f → (∀ i, f i ≠ 0) → ∃ g : GL ι R, ∀ i, (g : Matrix ι ι R) * f i * ((g⁻¹ : GL ι R) : Matrix ι ι R) = single i i 1 := by sorry
