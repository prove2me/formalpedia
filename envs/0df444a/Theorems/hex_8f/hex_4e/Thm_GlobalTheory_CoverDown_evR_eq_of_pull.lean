-- Prove2me | Theorems.hex_8f.hex_4e.Thm_GlobalTheory_CoverDown_evR_eq_of_pull
-- name    : GlobalTheory.CoverDown.evR_eq_of_pull
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T14:41:13.786181+00:00
-- url     : https://prove2.me/theorems/8f4e92cb-bc0b-5aa9-88c5-7f0950f32ae4
-- title:
--   Cover Down: ev R eq of pull
-- statement:
--   The Cover Down construction uses the ev R eq of pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntFrBelow.lean#L71-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntFrBelow.lean#L71-L88

import Mathlib
import Definitions.hex_4d.hex_14.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EightDvdNCol
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_97.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MulSmulIdemMem
import Definitions.hex_68.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WedgeNrmLeOfWedgeNormLe
import Definitions.hex_2c.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CongModRefl
import Definitions.hex_a4.hex_db.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IntegralOfFramedPointOverIntegral
import Definitions.hex_eb.hex_95.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_LiftBaseChange
import Definitions.hex_a3.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPullbackSectionToLevelCover
import Definitions.hex_ee.hex_5e.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_RelativeGroupHatForm
import Definitions.hex_61.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntFrBelow
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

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
open GlobalTheory GlobalTheory.CoverDown
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {n : ℕ} (d : DeltaDat Xo c n)

theorem GlobalTheory.CoverDown.evR_eq_of_pull {d : DeltaDat Xo c 0} {a : (E →+* ℂ) × ℕ → ℕ} {m : ℕ} {f : Rul Xo c} {g : Rul d.Xo₂ d.c₂}
    (hf : f ∈ sec Xo c a m) (hg : g ∈ sec d.Xo₂ d.c₂ a m) (h : GlobalTheory.LevPull.Pull d f g) {K : Type} [Field K]
    [Algebra c.F K] [Algebra d.c₂.F K] (hc : ∀ a : c.F, algebraMap d.c₂.F K (d.eF a) = algebraMap c.F K a)
    {y₂ : FrPt d.Xo₂ d.c₂ K} {y : FrPt Xo c K} (hy : FrOver d y₂ y) : evR d.Xo₂ d.c₂ g y₂ = evR Xo c f y := by sorry
