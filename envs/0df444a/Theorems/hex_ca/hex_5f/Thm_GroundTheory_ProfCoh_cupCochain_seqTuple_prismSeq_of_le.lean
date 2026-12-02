-- Prove2me | Theorems.hex_ca.hex_5f.Thm_GroundTheory_ProfCoh_cupCochain_seqTuple_prismSeq_of_le
-- name    : GroundTheory.ProfCoh.cupCochain_seqTuple_prismSeq_of_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T09:44:19.749323+00:00
-- url     : https://prove2.me/theorems/ca5f19fa-e2e9-5570-b725-104bcc2e3426
-- title:
--   Prof Coh: cup Cochain seq Tuple prism Seq of le
-- statement:
--   The Prof Coh construction uses the cup Cochain seq Tuple prism Seq of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincarePairs/ConjHomotopyFunCupCochainZeroRight.lean#L72-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincarePairs/ConjHomotopyFunCupCochainZeroRight.lean#L72-L86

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
variable {k Γ : Type u} [CommRing k] [Group Γ] {A B : Rep.{u} k Γ}

theorem GroundTheory.ProfCoh.cupCochain_seqTuple_prismSeq_of_le (g : Γ) {r s n : ℕ} (h : r + 1 + s = n)
    (F : (Fin (r + 1) → Γ) → A) (E : (Fin s → Γ) → B) (Y : ℕ → Γ) {i : ℕ} (hi : i ≤ r) :
    cupCochain h F E (seqTuple n (prismSeq g i Y)) =
      F (seqTuple (r + 1) (prismSeq g i Y)) ⊗ₜ[k] B.ρ (seqProd Y r)
        (conjCochainFun B g E (seqTuple s fun l => Y (r + l))) := by sorry
