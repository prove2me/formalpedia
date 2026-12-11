-- Prove2me | Theorems.hex_d3.hex_39.Thm_GlobalTheory_CplPt_exists_pt_frames
-- name    : GlobalTheory.CplPt.exists_pt_frames
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-11T05:06:15.671031+00:00
-- url     : https://prove2.me/theorems/d3399db7-22e1-53ce-ba34-ca18f68f1599
-- title:
--   Cpl Pt: exists pt frames
-- statement:
--   The Cpl Pt construction uses the exists pt frames property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ChartPointRightTranslateByLevelCoupledStep.lean#L222-L248
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ChartPointRightTranslateByLevelCoupledStep.lean#L222-L248

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_c1.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SmulCompSmul
import Definitions.hex_af.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatAdXMulLev
import Definitions.hex_8b.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AbsNormEqOfSplitFactor
import Definitions.hex_b2.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_XiAtCongInvariant
import Definitions.hex_00.hex_34.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralDivUniformizerOfRedZero
import Definitions.hex_b5.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChartPointRightTranslateByLevelCoupledStep
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.Ker Formalism.L2.DIV GlobalTheory.TwU GlobalTheory.TwV
open GlobalTheory.TopStep Formalism.L2.Forms Formalism.UG
noncomputable section
open GlobalTheory GlobalTheory.CplPt
open Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {X : Fields} {Pr : Primes X} {R : Ranks}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ} {mu : Tup X.F X.E X.K S} {u : Pr.Word} {j : ℕ}

theorem GlobalTheory.CplPt.exists_pt_frames (p : ChPt (R := R) sel mu u j) (g : ∀ P : rowSG Pr sel mu, GLint X.E (R.N j) P.1) :
    ∃ (q : ChPt (R := R) sel mu u j) (κ : GLQ X.E (R.N j) (rowSG Pr sel mu)),
      q.deco.1.N = p.deco.1.N ∧ q.deco.1.f = p.deco.1.f ∧ (∀ P, frsF sel mu q P = frsF sel mu p P * ((κ P)⁻¹).1) ∧
      ∀ P, redGL _ P.1 ((g P)⁻¹ * (κ P)⁻¹) = 1 ∧ (P.1 ∉ Pr.vGs → (κ P)⁻¹ = g P) := by sorry
