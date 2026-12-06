-- Prove2me | Theorems.hex_9d.hex_03.Thm_GlobalTheory_DegTop_boundedBy_pow_mul
-- name    : GlobalTheory.DegTop.boundedBy_pow_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:06:54.988483+00:00
-- url     : https://prove2.me/theorems/9d03ffb6-9f80-56d3-beca-8a01eaa7b8a2
-- title:
--   Deg Top: bounded By pow mul
-- statement:
--   The Deg Top construction uses the bounded By pow mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteDimensionalOfGrowthOn.lean#L259-L270
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteDimensionalOfGrowthOn.lean#L259-L270

import Mathlib
import Definitions.hex_84.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Multiplier
import Definitions.hex_57.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeDegreeGrowthChowFormIntegralityStatement
import Definitions.hex_96.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecZEqZeroOfGenVal
import Definitions.hex_dc.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnfoldingSectionsFiniteTypeStatement
import Definitions.hex_8c.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralDegreeOfNormBoundStatement
import Definitions.hex_e6.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_SiegelSpaceAlgebraHolds
import Definitions.hex_2a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalOfGrowthOn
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
open NumberField GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.DegCmp ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.Indef.Tree
open scoped ENNReal
open GlobalTheory GlobalTheory.DegTop
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {r : ℕ} {U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r} {x : ℝ}

theorem GlobalTheory.DegTop.boundedBy_pow_mul {Z : Comp Xo c} {σ : c.F →+* ℂ} (hσ : GoodEmb c σ) {G G' : WTZ E} (hG : Even G.2)
    (hG' : Even G'.2) {a : ℕ} {θ : Rul Xo c} (hb : BoundedBy U x Z σ (a • (G - G')) θ G a) (k : ℕ) {f : Rul Xo c}
    (hf : f ∈ cuspOn U Z ((a * k) • G')) : BoundedBy U x Z σ ((a * k) • G) (θ ^ k * f) G (a * k) := by sorry
