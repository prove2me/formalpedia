-- Prove2me | Theorems.hex_c0.hex_96.Thm_GroundTheory_ProfCoh_seqProd_prismSeq_of_le
-- name    : GroundTheory.ProfCoh.seqProd_prismSeq_of_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T09:44:21.393882+00:00
-- url     : https://prove2.me/theorems/c0964662-71a0-578c-9f97-7a7a71cf388f
-- title:
--   Prof Coh: seq Prod prism Seq of le
-- statement:
--   The Prof Coh construction uses the seq Prod prism Seq of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincarePairs/ConjHomotopyFunCupCochainZeroRight.lean#L43-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincarePairs/ConjHomotopyFunCupCochainZeroRight.lean#L43-L57

import Mathlib
import Definitions.hex_f4.hex_6e.Def_GroundTheory_ProfiniteCohomology_MackeyFormula_ConjHomotopy
import Definitions.hex_fc.hex_6c.Def_GroundTheory_TateCohomology_CupCochains
import Definitions.hex_dd.hex_0f.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_ConjHomotopyFunCupCochainZeroRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory TensorProduct Finset GroundTheory.GroupCoh
universe u
variable {Γ : Type*} [Group Γ]

theorem GroundTheory.ProfCoh.seqProd_prismSeq_of_le (g : Γ) {i r : ℕ} (hi : i ≤ r) (F : ℕ → Γ) :
    seqProd (prismSeq g i F) (r + 1) = seqProd F r * g := by sorry
