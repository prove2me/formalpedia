-- Prove2me | Theorems.hex_9a.hex_fe.Thm_UpperTheory_V_AlgebraTools_mem_topNil_iff_exists
-- name    : UpperTheory.V.AlgebraTools.mem_topNil_iff_exists
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:17:11.21048+00:00
-- url     : https://prove2.me/theorems/9afe53ef-807b-479a-ab67-56548c4f1575
-- title:
--   Algebra Tools: mem top Nil iff exists
-- statement:
--   The Algebra Tools construction uses the mem top Nil iff exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/TopNilDefs.lean#L24-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/TopNilDefs.lean#L24-L34

import Mathlib
import Definitions.hex_ae.hex_eb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_TopNilDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter
open UpperTheory UpperTheory.V UpperTheory.V.AlgebraTools
variable {R M κ : Type} [CommRing R] [AddCommGroup M] [Module R M]

theorem UpperTheory.V.AlgebraTools.mem_topNil_iff_exists {I : Ideal R} {T : κ → Module.End R M} {m : M} :
    m ∈ topNil I T ↔ ∀ i (j : ℕ), ∃ r : ℕ, (T i ^ r) m ∈ (I ^ j • ⊤ : Submodule R M) := by sorry
