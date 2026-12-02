-- Prove2me | Theorems.hex_87.hex_fe.Thm_GroundTheory_ProfCoh_conjHomotopyFun_cupCochain_zero_left
-- name    : GroundTheory.ProfCoh.conjHomotopyFun_cupCochain_zero_left
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T09:43:30.009508+00:00
-- url     : https://prove2.me/theorems/87feba9d-a142-573b-9267-e02d543d2ed3
-- title:
--   Prof Coh: conj Homotopy Fun cup Cochain zero left
-- statement:
--   The Prof Coh construction uses the conj Homotopy Fun cup Cochain zero left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincarePairs/ConjHomotopyFunCupCochainZeroRight.lean#L129-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincarePairs/ConjHomotopyFunCupCochainZeroRight.lean#L129-L141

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

theorem GroundTheory.ProfCoh.conjHomotopyFun_cupCochain_zero_left (g : Γ) {s m : ℕ} (h : 0 + (s + 1) = m + 1)
    (F : (Fin 0 → Γ) → A) (E : (Fin (s + 1) → Γ) → B) :
    conjHomotopyFun (A ⊗ B) g m (cupCochain h F E) =
      cupCochain (show 0 + s = m by omega) F (conjHomotopyFun B g s E) := by sorry
