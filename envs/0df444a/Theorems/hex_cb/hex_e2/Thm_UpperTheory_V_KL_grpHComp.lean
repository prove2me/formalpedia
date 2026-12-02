-- Prove2me | Theorems.hex_cb.hex_e2.Thm_UpperTheory_V_KL_grpHComp
-- name    : UpperTheory.V.KL.grpHComp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T10:54:08.968787+00:00
-- url     : https://prove2.me/theorems/cbe2fd28-74de-5be3-b2e9-5a14d57ff215
-- title:
--   KL: grp HComp
-- statement:
--   The KL construction uses the grp HComp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/TensorHomCubes/GrpHComp.lean#L5-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/TensorHomCubes/GrpHComp.lean#L5-L12

import Definitions.hex_07.hex_0b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TensorHomCubes_StabDirectedSystem
import Definitions.hex_39.hex_f0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TensorHomCubes_GrpHComp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Simplicial UpperTheory.V.KL

theorem UpperTheory.V.KL.grpHComp :
    (∀ (G : Type) [Group G] (n : ℕ), grpHMap (MonoidHom.id G) n = 𝟙 _) ∧
      ∀ (G H K : Type) [Group G] [Group H] [Group K] (f : G →* H) (g : H →* K) (n : ℕ),
        grpHMap (g.comp f) n = grpHMap f n ≫ grpHMap g n := by sorry
