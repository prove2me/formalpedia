-- Prove2me | Theorems.hex_9c.hex_ee.Thm_UpperTheory_V_Pa_pl_gen
-- name    : UpperTheory.V.Pa.pl_gen
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:03:41.850493+00:00
-- url     : https://prove2.me/theorems/9cee8b12-a647-5792-8645-8a42ad1a22e1
-- title:
--   Pa: pl gen
-- statement:
--   The Pa construction uses the pl gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/SeparableMatrixStability/PlGen.lean#L7-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/SeparableMatrixStability/PlGen.lean#L7-L45

import Definitions.hex_4f.hex_c9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_MapEta
import Definitions.hex_a1.hex_ae.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_PlProps
import Definitions.hex_bd.hex_87.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_ProBurnside
import Definitions.hex_28.hex_8b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_PlGen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix Filter UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.AlgebraTools UpperTheory.V.Pa

theorem UpperTheory.V.Pa.pl_gen :
    ∀ (l : ℕ) [Fact l.Prime] (Γ : Type) [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [TotallyDisconnectedSpace Γ] (H : Subgroup Γ) [H.Normal], IsOpen (H : Set Γ) → PL l H = ⊥ → Finite (HomL l H) → TopFG Γ ∧ ∀ b : ℕ, Nat.card (HomL l H) ≤ b → ∃ z : Fin b → H, TopGen (Set.range z) := by sorry
