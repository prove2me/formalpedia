-- Prove2me | Theorems.hex_98.hex_41.Thm_GlobalTheory_T_mem_realLie_iff_traceFree_skew_signs
-- name    : GlobalTheory.T.mem_realLie_iff_traceFree_skew_signs
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T14:54:07.156769+00:00
-- url     : https://prove2.me/theorems/9841d93b-1a4f-5173-8584-a7fde61a328c
-- title:
--   T: mem real Lie iff trace Free skew signs
-- statement:
--   The T construction uses the mem real Lie iff trace Free skew signs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemRealLieIffTraceFreeSkewSignsStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemRealLieIffTraceFreeSkewSignsStatement.lean#L8-L9

import Mathlib
import Definitions.hex_6a.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemRealLieIffTraceFreeSkewSigns
import Mathlib
import Definitions.hex_b4.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetNeZeroOfIsIdent
import Definitions.hex_4b.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemRealLieIffTraceFreeSkewSignsStatement
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_GenericFreeness_HasBasisAway_comap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix GlobalTheory.SUVol ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.CovTop.VolUp GlobalTheory.CovTop.VolUp.FrameBox
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.mem_realLie_iff_traceFree_skew_signs : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (κ : Type) (p q : κ → ℕ) (Ψ : Finset (E →+* ℂ)) (G : Matrix (Fin r) (Fin r) E) (x : Frame Ψ r) (σ : κ ≃ Ψ) (A : ∀ ρ, Matrix (Fin (p ρ) ⊕ Fin (q ρ)) (Fin r) ℂ) (e : ∀ ρ, Fin (p ρ) ⊕ Fin (q ρ) ≃ Fin r), IsIdent p q Ψ G x σ A e → ∀ Y : EuclideanSpace ℂ (Ψ × Fin r × Fin r), Y ∈ (realLie Ψ G).comap (fromFrame x) ↔ SkewCond (sgnR σ e) Y := by sorry
