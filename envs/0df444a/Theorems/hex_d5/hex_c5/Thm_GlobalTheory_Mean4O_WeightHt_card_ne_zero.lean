-- Prove2me | Theorems.hex_d5.hex_c5.Thm_GlobalTheory_Mean4O_WeightHt_card_ne_zero
-- name    : GlobalTheory.Mean4O.WeightHt.card_ne_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:28:27.361667+00:00
-- url     : https://prove2.me/theorems/d5c59f95-f440-59ef-bc34-b4a00cd69d0b
-- title:
--   Weight Ht: card ne zero
-- statement:
--   The Weight Ht construction uses the card ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PointHeightWeightedFiberSum.lean#L16-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PointHeightWeightedFiberSum.lean#L16-L30

import Mathlib
import Definitions.hex_e6.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumLifts
import Definitions.hex_ff.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointHeightWeightedFiberSum
import Theorems.hex_3a.hex_ad.Thm_GlobalTheory_TorusUnit_IsCharNear_residueField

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
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ArInt GlobalTheory.Mean4 GlobalTheory.Mean4O
open GlobalTheory GlobalTheory.Mean4O GlobalTheory.Mean4O.WeightHt
variable {F : Type} [Field F] [NumberField F] {Y : Var F} (V : Cover Y)

theorem GlobalTheory.Mean4O.WeightHt.card_ne_zero (w : V.G) (hw : IsClosed ({w} : Set V.G)) :
    (Nat.card (V.X.residueField (V.j w) →+* ℂ) : ℝ) ≠ 0 := by sorry
