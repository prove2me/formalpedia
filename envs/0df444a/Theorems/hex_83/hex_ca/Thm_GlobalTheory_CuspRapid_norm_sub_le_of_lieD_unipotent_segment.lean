-- Prove2me | Theorems.hex_83.hex_ca.Thm_GlobalTheory_CuspRapid_norm_sub_le_of_lieD_unipotent_segment
-- name    : GlobalTheory.CuspRapid.norm_sub_le_of_lieD_unipotent_segment
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T02:11:50.376692+00:00
-- url     : https://prove2.me/theorems/83ca8999-3a47-5f27-9502-75f7ad0ec428
-- title:
--   Cusp Rapid: norm sub le of lie D unipotent segment
-- statement:
--   The Cusp Rapid construction uses the norm sub le of lie D unipotent segment property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormSubLeOfLieDerivativeUnipotentSegment.lean#L11-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormSubLeOfLieDerivativeUnipotentSegment.lean#L11-L42

import Mathlib
import Definitions.hex_29.hex_37.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspRapidDecaySiegelGL_ef5aadc944433f57
import Definitions.hex_b0.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfMemSpanK
import Definitions.hex_38.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormSubLeOfLieDerivativeUnipotentSegment
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep GlobalTheory.CuspQuot GlobalTheory.AutGrowth MeasureTheory GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Reduction
open GlobalTheory GlobalTheory.CuspRapid

theorem GlobalTheory.CuspRapid.norm_sub_le_of_lieD_unipotent_segment (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ)
    (ψ : Sm E a) (g : GA E a) (n : Matrix (Fin a) (Fin a) (Cinf E)) (u : ℝ → GL (Fin a) (Cinf E)) (M : ℝ)
    (hn : n * n = 0) (hu : ∀ τ : ℝ, (u τ).val = 1 + τ • n)
    (hM : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ‖lieD (toL n) ψ.1 (g * infGL E a (u τ))‖ ≤ M) :
    ‖ψ.1 (g * infGL E a (u 1)) - ψ.1 g‖ ≤ M := by sorry
