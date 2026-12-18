-- Prove2me | Theorems.hex_86.hex_6e.Thm_GlobalTheory_T_height_valuation_le_recursive
-- name    : GlobalTheory.T.height_valuation_le_recursive
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-17T22:40:48.434397+00:00
-- url     : https://prove2.me/theorems/866ec3a4-61e6-5a3d-93eb-4ec1b5078f18
-- title:
--   T: height valuation le recursive
-- statement:
--   The T construction uses the height valuation le recursive property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeightValuationLeRecursiveStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeightValuationLeRecursiveStatement.lean#L10-L11

import Mathlib
import Definitions.hex_3e.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightValuationLeRecursive
import Mathlib
import Definitions.hex_76.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeVolSlopeOfTendsto
import Definitions.hex_c0.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightValuationLeRecursiveStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovHt.Link GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.Cartier GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.height_valuation_le_recursive : GlobalTheory.CovHt.HTDiag.DiagBound → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] [IsGalois ℚ E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (p : ℕ) (pl : HeightOneSpectrum (𝓞 c.F)), p.Prime → (p : 𝓞 c.F) ∈ pl.asIdeal → ∀ w ∈ (htVals Xo c).1 pl, ∃ v ∈ (recVals Xo c).1 pl, ∀ (u : AllWt.Weight Dw), ∀ f ∈ secZ Xo c (exOf Dw u 0), v f ≤ w f + (((vLa pl (p : c.F) : ℝ) * htEx E p * l1 u : ℝ) : EReal) := by sorry
