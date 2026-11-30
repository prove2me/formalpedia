-- Prove2me | Theorems.hex_8e.hex_8c.Thm_UpperTheory_V_AlgebraTools_det_mem_of_rel
-- name    : UpperTheory.V.AlgebraTools.det_mem_of_rel
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T13:54:58.516997+00:00
-- url     : https://prove2.me/theorems/8e8c0a30-3c90-58f0-b2ef-502bbfa3b6f9
-- title:
--   Algebra Tools: det mem of rel
-- statement:
--   The Algebra Tools construction uses the det mem of rel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/CaDetAdj.lean#L6-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/CaDetAdj.lean#L6-L18

import Mathlib
import Definitions.hex_f8.hex_f9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_DetLocus
import Definitions.hex_40.hex_8e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CaDetAdj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing UpperTheory.V.AlgebraTools

theorem UpperTheory.V.AlgebraTools.det_mem_of_rel :
    ∀ (P : Type) [CommRing P] (ι : Type) [Fintype ι] [DecidableEq ι] (z : Matrix ι ι P) (m : ι → P)
      (Q : Ideal P), Q.IsPrime → relIdeal z m ≤ Q → (∃ j, m j ∉ Q) → detIdeal z m ≤ Q := by sorry
