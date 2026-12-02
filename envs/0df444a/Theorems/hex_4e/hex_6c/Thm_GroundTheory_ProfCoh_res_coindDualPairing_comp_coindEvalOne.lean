-- Prove2me | Theorems.hex_4e.hex_6c.Thm_GroundTheory_ProfCoh_res_coindDualPairing_comp_coindEvalOne
-- name    : GroundTheory.ProfCoh.res_coindDualPairing_comp_coindEvalOne
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T11:17:46.690963+00:00
-- url     : https://prove2.me/theorems/4e6c50ef-6aa1-5141-9cf9-769df46e7950
-- title:
--   Prof Coh: res coind Dual Pairing comp coind Eval One
-- statement:
--   The Prof Coh construction uses the res coind Dual Pairing comp coind Eval One property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincareDuality/InducedDual.lean#L85-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincareDuality/InducedDual.lean#L85-L95

import Mathlib
import Definitions.hex_ca.hex_1e.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_NsmulEqZeroOfNonemptyAddEquiv
import Definitions.hex_28.hex_a0.Def_GroundTheory_ProfiniteCohomology_CupProducts_Projection
import Definitions.hex_88.hex_9d.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_InducedDual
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
open CategoryTheory MonoidalCategory
universe u
variable {k Γ : Type u} [CommRing k] [Group Γ] (W : Subgroup Γ) (V : Type u) [AddCommGroup V]
  [Module k V]
variable (D : Rep.{u} k Γ)

theorem GroundTheory.ProfCoh.res_coindDualPairing_comp_coindEvalOne :
    (Rep.resFunctor W.subtype).map (coindDualPairing W V D) ≫
        coindEvalOne W (Rep.res W.subtype D) =
      resTensorHom W.subtype (coindEvalOne W (Rep.trivial k W V))
          (coindEvalOne W (dualRep (Rep.res W.subtype D) (Rep.trivial k W V))) ≫
        evalPairing (Rep.res W.subtype D) (Rep.trivial k W V) := by sorry
