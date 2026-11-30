-- Prove2me | Theorems.hex_5c.hex_7f.Thm_GlobalTheory_FlatLine_ConstSec_prod_spec
-- name    : GlobalTheory.FlatLine.ConstSec.prod_spec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T23:09:59.941388+00:00
-- url     : https://prove2.me/theorems/5c7f27e9-096b-5fdf-b76c-378d2b970e7e
-- title:
--   Const Sec: prod spec
-- statement:
--   The Const Sec construction uses the prod spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ExistsFlatSecRankZero.lean#L669-L672
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ExistsFlatSecRankZero.lean#L669-L672

import Mathlib
import Definitions.hex_7d.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsProbabilityMeasureMuPart
import Definitions.hex_c6.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_BeSumStatementIffDefectSumBound
import Definitions.hex_31.hex_45.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompSplitPfB
import Definitions.hex_42.hex_ef.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompSplitPfD
import Definitions.hex_32.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompHt
import Definitions.hex_59.hex_5f.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_FinitePlaceArcs_BeSumPf
import Definitions.hex_46.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFlatSecRankZero
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlatLine
open NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.DifferentConjugateDefects
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt
  Formalism.L2.Pj.CompSplitPfB
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H}
variable {c : Coeff l}
variable {Xo : Moduli Dw l}
variable {r : ℕ} (U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r) (x : ℝ)
open GlobalTheory.FlatLine.ConstSec
variable {U x} {Z : Comp Xo c} {la la' : Weight Dw} {δ δ' : HeightOneSpectrum (𝓞 c.F) → ℝ}
variable {ι : Type} {lb : ι → Weight Dw} {ε : ι → HeightOneSpectrum (𝓞 c.F) → ℝ}

theorem GlobalTheory.FlatLine.ConstSec.prod_spec (h : HasPts U Z) (T : Finset ι) (s : ∀ i, ConstSec U x Z (lb i) (ε i)) :
    (prod h T s).sig = idem Z * ∏ i ∈ T, (s i).sig ∧ (prod h T s).inv = idem Z * ∏ i ∈ T, (s i).inv ∧
      (prod h T s).cInf = ∏ i ∈ T, (s i).cInf ∧ (prod h T s).rho_vw = ∑ i ∈ T, (s i).rho_vw ∧
      (prod h T s).deg = ∑ i ∈ T, (s i).deg := by sorry
