-- Prove2me | Theorems.hex_61.hex_a6.Thm_GlobalTheory_GoodPos_cols_fb
-- name    : GlobalTheory.GoodPos.cols_fb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T06:30:01.89372+00:00
-- url     : https://prove2.me/theorems/61a65a45-7e01-5896-baea-d7a291fa335e
-- title:
--   Good Pos: cols fb
-- statement:
--   The Good Pos construction uses the cols fb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SmulColMul.lean#L310-L333
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SmulColMul.lean#L310-L333

import Mathlib
import Definitions.hex_55.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SmallPair
import Definitions.hex_f2.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemHomLatticeCompletionIffSupportedMaps
import Definitions.hex_d7.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicPointComponentsAtPlacesLatticesVacua
import Definitions.hex_a0.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualSplitComponentIsLatticeStabilizerEq
import Definitions.hex_22.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsSelfDualLatticeAtPlaceLatticeCompletion
import Definitions.hex_f5.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FractionalIdealCompletionLocallyPrincipal
import Definitions.hex_6b.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_EventuallyIncAMulMemIntAt
import Definitions.hex_01.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LatticeLocalEqIntegralAlmostAll
import Definitions.hex_eb.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilDatumAtPlaceEqLatticeIntertwinerMulDetChar
import Definitions.hex_d3.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SmulColMul
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Matrix ValuativeRel IsLocalRing
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil GlobalTheory.SeeSaw GlobalTheory.FinPl GlobalTheory.FinPlLoc GlobalTheory.IwaPlace NumberField Filter
open scoped TensorProduct nonZeroDivisors
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
open GlobalTheory GlobalTheory.GoodPos
variable {D : D7}

theorem GlobalTheory.GoodPos.cols_fb {V V₀ W W₀ : HSp D} {σ : ℕ} (d : HypDec V V₀ (σ + 1)) (d' : HypDec W W₀ σ) (z : Fin W₀.rank → D.host.E)
    {LV : Lat V} {LW : Lat W} {LW₀ : Lat W₀} {x : Pl D} {α m : (AE D)ˣ} {b : Fin (σ + 1) → (AE D)ˣ} {b' : Fin σ → (AE D)ˣ}
    (hb : ∀ i, b i.castSucc = α * b' i) (hl : b (Fin.last σ) = α * m)
    (hα : ∀ y, y ∈ latA W LW (· = x) ↔ ((α⁻¹ : (AE D)ˣ) : AE D) • y ∈ latV W LW (· = x))
    (hV : ∀ i, ∀ a ∈ idAt D (· = x), colMul d.jX i a ∈ latV V LV (· = x) ↔
      (((b i)⁻¹ : (AE D)ˣ) : AE D) * a ∈ intAt D (· = x))
    (hW : ∀ i, ∀ a ∈ idAt D (· = x), colMul d'.jX i a ∈ latV W LW (· = x) ↔
      (((b' i)⁻¹ : (AE D)ˣ) : AE D) * a ∈ intAt D (· = x))
    (hmono : MonoAt d' LW LW₀ x)
    (hz : ∀ a ∈ idAt D (· = x), a • ratV z ∈ latV W₀ LW₀ (· = x) ↔ ((m⁻¹ : (AE D)ˣ) : AE D) * a ∈ intAt D (· = x)) :
    ColsAt d (xLast d' z) LV LW x := by sorry
