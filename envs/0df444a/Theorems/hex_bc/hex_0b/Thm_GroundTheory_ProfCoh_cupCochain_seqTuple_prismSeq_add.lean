-- Prove2me | Theorems.hex_bc.hex_0b.Thm_GroundTheory_ProfCoh_cupCochain_seqTuple_prismSeq_add
-- name    : GroundTheory.ProfCoh.cupCochain_seqTuple_prismSeq_add
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T09:44:20.581151+00:00
-- url     : https://prove2.me/theorems/bc0b9d4c-566a-59e2-9cda-72e49f2b8e22
-- title:
--   Prof Coh: cup Cochain seq Tuple prism Seq add
-- statement:
--   The Prof Coh construction uses the cup Cochain seq Tuple prism Seq add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincarePairs/ConjHomotopyFunCupCochainZeroRight.lean#L88-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincarePairs/ConjHomotopyFunCupCochainZeroRight.lean#L88-L101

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

theorem GroundTheory.ProfCoh.cupCochain_seqTuple_prismSeq_add (g : Γ) {r s n : ℕ} (h : r + (s + 1) = n)
    (F : (Fin r → Γ) → A) (E : (Fin (s + 1) → Γ) → B) (Y : ℕ → Γ) (j : ℕ) :
    cupCochain h F E (seqTuple n (prismSeq g (r + j) Y)) =
      F (seqTuple r Y) ⊗ₜ[k] B.ρ (seqProd Y r)
        (E (seqTuple (s + 1) (prismSeq g j fun l => Y (r + l)))) := by sorry
