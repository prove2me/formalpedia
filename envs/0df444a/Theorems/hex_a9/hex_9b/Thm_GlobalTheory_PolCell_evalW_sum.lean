-- Prove2me | Theorems.hex_a9.hex_9b.Thm_GlobalTheory_PolCell_evalW_sum
-- name    : GlobalTheory.PolCell.evalW_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T17:04:01.190102+00:00
-- url     : https://prove2.me/theorems/a99b2ff0-91b5-58d3-85fa-fc5d87bf8a84
-- title:
--   Pol Cell: eval W sum
-- statement:
--   The Pol Cell construction uses the eval W sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsStrictIff.lean#L42-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsStrictIff.lean#L42-L47

import Mathlib
import Definitions.hex_c0.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEqAddOfRedVEq
import Definitions.hex_c1.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonnegSumSmulIntBilinFormToRealMemPsdConeStatement
import Definitions.hex_30.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsStrictIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan
open GlobalTheory GlobalTheory.PolCell
variable {X : Type} [AddCommGroup X] {m : ℕ}

theorem GlobalTheory.PolCell.evalW_sum (w : (X × X) →₀ ℤ) (t : Fin m → ℝ) (u : Fin m → LinearMap.BilinForm ℤ X) :
    evalW w (∑ i, t i • toReal (u i)) = ∑ i, t i * linW w (u i) := by sorry
