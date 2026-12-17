-- Prove2me | Theorems.hex_d2.hex_8d.Thm_GlobalTheory_ChernConjForm_cHess_comp_conjV
-- name    : GlobalTheory.ChernConjForm.cHess_comp_conjV
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T09:47:45.337011+00:00
-- url     : https://prove2.me/theorems/d28db092-85f5-5876-993e-be4441a4eeec
-- title:
--   Chern Conj Form: c Hess comp conj V
-- statement:
--   The Chern Conj Form construction uses the c Hess comp conj V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChernFormConjSwap.lean#L26-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChernFormConjSwap.lean#L26-L32

import Mathlib
import Definitions.hex_27.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstChernFormPullback
import Definitions.hex_fc.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChIntInvariantUnderConjugation
import Definitions.hex_ef.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernFormConjSwap
import Theorems.hex_d0.hex_8e.Thm_GlobalTheory_ChernConj_cHess_comp_conjV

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

theorem GlobalTheory.ChernConjForm.cHess_comp_conjV {n : ℕ} {g : V n → ℂ} {y : V n} (hg : ContDiffAt ℝ 2 g y) :
    cHess n (g ∘ conjV n) (conjV n y) = (cHess n g y)ᵀ := by sorry
