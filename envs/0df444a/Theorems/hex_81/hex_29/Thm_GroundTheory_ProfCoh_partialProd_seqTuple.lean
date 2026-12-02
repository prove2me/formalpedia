-- Prove2me | Theorems.hex_81.hex_29.Thm_GroundTheory_ProfCoh_partialProd_seqTuple
-- name    : GroundTheory.ProfCoh.partialProd_seqTuple
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T09:44:20.457611+00:00
-- url     : https://prove2.me/theorems/81292067-9ae0-5aaa-82bf-adbc9bc30122
-- title:
--   Prof Coh: partial Prod seq Tuple
-- statement:
--   The Prof Coh construction uses the partial Prod seq Tuple property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincarePairs/ConjHomotopyFunCupCochainZeroRight.lean#L25-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincarePairs/ConjHomotopyFunCupCochainZeroRight.lean#L25-L33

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

theorem GroundTheory.ProfCoh.partialProd_seqTuple {n : ℕ} (F : ℕ → Γ) (r : ℕ) (hr : r < n + 1) :
    Fin.partialProd (seqTuple n F) ⟨r, hr⟩ = seqProd F r := by sorry
