-- Prove2me | Theorems.hex_bf.hex_78.Thm_GlobalTheory_T_valuation_power_bounds
-- name    : GlobalTheory.T.valuation_power_bounds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T14:49:16.38322+00:00
-- url     : https://prove2.me/theorems/bf78e7a1-bce1-5533-87a1-842e561f400f
-- title:
--   T: valuation power bounds
-- statement:
--   The T construction uses the valuation power bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValuationPowerBoundsStatement.lean#L9-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValuationPowerBoundsStatement.lean#L9-L13

import Mathlib
import Definitions.hex_26.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationPowerBounds
import Mathlib
import Definitions.hex_21.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNonarchimedeanW
import Definitions.hex_9f.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationPowerBoundsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam.Pad GlobalTheory.TrivFlag GlobalTheory.WholeFlag GlobalTheory.ConstLat
open scoped Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.valuation_power_bounds : ∀ {F : Type} [Field F] [NumberField F] (p n k : ℕ), p.Prime → n ≠ 0 → ∃ k' : ℕ,
    ∀ v : HeightOneSpectrum (𝓞 F), resP v = p → ∀ e : Ext v,
      e.w (p : AlgebraicClosure F) ^ k' / e.w (n : AlgebraicClosure F) ^ 3 ≤ e.w (p : AlgebraicClosure F) ^ k ∧
      e.w (p : AlgebraicClosure F) ^ k' / e.w (n : AlgebraicClosure F) ^ 2 < 1 ∧ e.w (p : AlgebraicClosure F) ^ k' < 1 := by sorry
