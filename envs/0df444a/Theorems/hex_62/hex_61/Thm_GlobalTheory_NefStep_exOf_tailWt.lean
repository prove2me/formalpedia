-- Prove2me | Theorems.hex_62.hex_61.Thm_GlobalTheory_NefStep_exOf_tailWt
-- name    : GlobalTheory.NefStep.exOf_tailWt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T12:56:19.050537+00:00
-- url     : https://prove2.me/theorems/626192ac-cac3-5396-abad-d06a95cf3753
-- title:
--   Nef Step: ex Of tail Wt
-- statement:
--   The Nef Step construction uses the ex Of tail Wt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExOfHeadWt.lean#L27-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExOfHeadWt.lean#L27-L45

import Mathlib
import Definitions.hex_f0.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqLastAddGaps
import Definitions.hex_8e.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CuspIso
import Definitions.hex_e2.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WellChosen
import Definitions.hex_3f.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_P22
import Definitions.hex_65.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExOfHeadWt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory Formalism.L2.Pj Formalism.BasicNotions
open GlobalTheory GlobalTheory.CechPic GlobalTheory.CompHS GlobalTheory.CovTop
open GlobalTheory.AllWt (Psi)
open GlobalTheory.HSApp
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NefStep
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
open Classical

theorem GlobalTheory.NefStep.exOf_tailWt (τ : Psi H) (k : ℕ) (hk : Dw.p ≤ k) :
    AllWt.exOf Dw (GlobalTheory.NefWt.tailWt τ k) 0 = stepEx (conjEmb τ.1) (Dw.p + Dw.q - 1 - k) := by sorry
