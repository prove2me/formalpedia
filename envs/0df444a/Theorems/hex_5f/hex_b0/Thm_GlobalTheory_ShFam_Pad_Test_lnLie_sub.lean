-- Prove2me | Theorems.hex_5f.hex_b0.Thm_GlobalTheory_ShFam_Pad_Test_lnLie_sub
-- name    : GlobalTheory.ShFam.Pad.Test.lnLie_sub
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T02:00:42.536594+00:00
-- url     : https://prove2.me/theorems/5fb0ee24-7811-5dd9-8af9-6c91644c8a03
-- title:
--   Test: ln Lie sub
-- statement:
--   The Test construction uses the ln Lie sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/AdmissibleStageOfPackage.lean#L278-L320
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/AdmissibleStageOfPackage.lean#L278-L320

import Mathlib
import Definitions.hex_f8.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AmpleOnAbelianBase
import Definitions.hex_6f.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_SystemPrimesDistinctLevelsGeThree
import Definitions.hex_5c.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LeftEqIffLieVecSmul
import Definitions.hex_d5.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsStalkFactor
import Definitions.hex_45.hex_40.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GrNormPosOfBasis
import Definitions.hex_60.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SubRkOfPsiOfEqRkOfCEmb
import Definitions.hex_e2.hex_7d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdmissibleStageOfPackage
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.Toroidal
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Pad.Test
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l}

theorem GlobalTheory.ShFam.Pad.Test.lnLie_sub (hB : HTBoundSt) {Z : Model Xo c (algebraMap (𝓞 c.F) c.F)} {Ω : Type} [Field Ω] (y : FlagPt Z Ω)
    (p : ℕ) [hp : Fact p.Prime] (io : Ω →+* ℂ_[p]) (τ : E →+* ℂ) (k : ℕ) :
    0 ≤ y.lnLie io p false τ k - y.lnLie io p true τ k ∧
      y.lnLie io p false τ k - y.lnLie io p true τ k ≤ 1 / ((p : ℝ) - 1) * Real.log p := by sorry
