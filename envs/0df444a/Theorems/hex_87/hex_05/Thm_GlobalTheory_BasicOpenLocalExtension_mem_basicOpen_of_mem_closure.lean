-- Prove2me | Theorems.hex_87.hex_05.Thm_GlobalTheory_BasicOpenLocalExtension_mem_basicOpen_of_mem_closure
-- name    : GlobalTheory.BasicOpenLocalExtension.mem_basicOpen_of_mem_closure
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T05:32:51.592187+00:00
-- url     : https://prove2.me/theorems/8705cb58-a7e6-56b8-948f-d8b869d77665
-- title:
--   Basic Open Local Extension: mem basic Open of mem closure
-- statement:
--   The Basic Open Local Extension construction uses the mem basic Open of mem closure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemBasicOpenOfMemClosure.lean#L75-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemBasicOpenOfMemClosure.lean#L75-L88

import Definitions.hex_a8.hex_97.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_FiniteCohPushforwardIffOfIsClosedImmersion
import Definitions.hex_b0.hex_da.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemBasicOpenOfMemClosure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open GlobalTheory GlobalTheory.BasicOpenLocalExtension

theorem GlobalTheory.BasicOpenLocalExtension.mem_basicOpen_of_mem_closure {T Z : Scheme.{0}} (γ : T ⟶ Z) (W : Z.Opens) (z : Z)
    (hz : z ∈ closure (Set.range γ)) (hW : z ∈ W) (u v : Γ(Z, W))
    (h : γ.app W v * γ.app W u = 1) : z ∈ Z.basicOpen v := by sorry
