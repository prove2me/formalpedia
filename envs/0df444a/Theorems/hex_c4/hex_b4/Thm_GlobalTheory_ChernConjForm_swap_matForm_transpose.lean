-- Prove2me | Theorems.hex_c4.hex_b4.Thm_GlobalTheory_ChernConjForm_swap_matForm_transpose
-- name    : GlobalTheory.ChernConjForm.swap_matForm_transpose
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T09:42:25.914095+00:00
-- url     : https://prove2.me/theorems/c4b488b2-ad87-56df-91fc-b2e336c0be6f
-- title:
--   Chern Conj Form: swap mat Form transpose
-- statement:
--   The Chern Conj Form construction uses the swap mat Form transpose property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChernFormConjSwap.lean#L17-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChernFormConjSwap.lean#L17-L24

import Mathlib
import Definitions.hex_27.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstChernFormPullback
import Definitions.hex_fc.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChIntInvariantUnderConjugation
import Definitions.hex_ef.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernFormConjSwap
import Theorems.hex_89.hex_1a.Thm_GlobalTheory_AbLaw_CechOne_IsCocycle_swap
import Theorems.hex_eb.hex_6f.Thm_GlobalTheory_IsSymplecticBasisOfType_swap
import Theorems.hex_9f.hex_b1.Thm_GlobalTheory_IsSymplecticBasis_swap
import Theorems.hex_90.hex_96.Thm_GlobalTheory_IsSymplecticFamily_swap
import Theorems.hex_b3.hex_85.Thm_GlobalTheory_SqZero_IsAway_swap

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
open CategoryTheory AlgebraicGeometry Set Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.L2DbarEstimates (V cHess wd wdb)
open GlobalTheory GlobalTheory.CxPts GlobalTheory.CxForm GlobalTheory.LineForm GlobalTheory.ChernTop GlobalTheory.Points GlobalTheory.ChartGlue GlobalTheory.ConjChart GlobalTheory.ShFam
open scoped ComplexConjugate
open GlobalTheory GlobalTheory.ChernConjForm

theorem GlobalTheory.ChernConjForm.swap_matForm_transpose {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) :
    swap (matForm n Hᵀ : Alt n) = -(matForm n H : Alt n) := by sorry
