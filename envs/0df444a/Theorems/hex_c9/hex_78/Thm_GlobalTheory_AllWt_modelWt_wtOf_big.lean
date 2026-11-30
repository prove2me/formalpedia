-- Prove2me | Theorems.hex_c9.hex_78.Thm_GlobalTheory_AllWt_modelWt_wtOf_big
-- name    : GlobalTheory.AllWt.modelWt_wtOf_big
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T21:13:40.922905+00:00
-- url     : https://prove2.me/theorems/c9786e2b-8bfd-5120-9510-b2ed4c5ef783
-- title:
--   All Wt: model Wt wt Of big
-- statement:
--   The All Wt construction uses the model Wt wt Of big property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/IsProbabilityMeasureMuPart.lean#L406-L411
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/IsProbabilityMeasureMuPart.lean#L406-L411

import Mathlib
import Definitions.hex_20.hex_9e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspidalL2Subspace
import Definitions.hex_ad.hex_7e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompOrd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_1a.hex_c5.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_QuotRealize
import Definitions.hex_7f.hex_07.Def_Formalism_MeanHeightDescent_AverageDegreeBounds_GlobalBoundRefinements
import Definitions.hex_a8.hex_9d.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_SectionInputData
import Definitions.hex_7d.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsProbabilityMeasureMuPart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AllWt
open NumberField IsDedekindDomain MeasureTheory Module
open AlgebraicGeometry CategoryTheory Limits ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.BasicNotions Formalism.BasicNotions.TH
  Formalism.L2.Theta
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H}
variable (Xo : Moduli Dw l) (c : Coeff l)
variable {Xo c}
variable {r : ℕ}

theorem GlobalTheory.AllWt.modelWt_wtOf_big {σ : c.F →+* ℂ} (U : Unf Xo c σ r) (la : Weight Dw) (m : ℤ) (k : U.Comp)
    (hq : (U.X k).p0 = Dw.q) (τ : Psi H) (hτ : relab c σ τ.1 ∈ (U.X k).Ψ) (i : ℕ) (hi : i < Dw.p)
    (hr : Dw.q + i < r) : modelWt U (wtOf Dw la m) k ⟨_, hτ⟩ ⟨_, hr⟩ = la τ ⟨i, by omega⟩ := by sorry
