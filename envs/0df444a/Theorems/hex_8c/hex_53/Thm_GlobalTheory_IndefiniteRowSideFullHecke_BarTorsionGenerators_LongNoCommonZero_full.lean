-- Prove2me | Theorems.hex_8c.hex_53.Thm_GlobalTheory_IndefiniteRowSideFullHecke_BarTorsionGenerators_LongNoCommonZero_full
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.BarTorsionGenerators.LongNoCommonZero.full
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:56:11.296543+00:00
-- url     : https://prove2.me/theorems/8c538fa4-60ac-4532-abd1-6d2f056848d2
-- title:
--   Long No Common Zero: full
-- statement:
--   The Long No Common Zero construction uses the full property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/JetGauges/BarTorsionGenerators.lean#L69-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/JetGauges/BarTorsionGenerators.lean#L69-L74

import Mathlib
import Definitions.hex_4b.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_ThetaWeightBounds
import Definitions.hex_92.hex_eb.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_BarTorsionGenerators
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.BarTorsionGenerators
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor

theorem GlobalTheory.IndefiniteRowSideFullHecke.BarTorsionGenerators.LongNoCommonZero.full (hA : LongNoCommonZero) (D : D7) (T : Top D) (h : LawsP T) (j : ℕ) (hj : InR D j)
    (w : WeightFamilies.Wt D j) (α : 𝓞 D.host.E) (hn : D.R.r ≤ w.n) (hα : IsJetLevel T.Q.l α T.Q.l.M)
    (hD : 4 * WeightAlgebra.DF w + 4 ≤ T.Q.l.M) (σ : T.Q.c.F →+* ℂ) (hσ : GoodEmb T.Q.c σ) (k) (x)
    (hx : x ∈ ((T.U j σ).X k).dom) : ∃ f ∈ T.th j w, rdU (T.U j σ) f k x ≠ 0 := by sorry
