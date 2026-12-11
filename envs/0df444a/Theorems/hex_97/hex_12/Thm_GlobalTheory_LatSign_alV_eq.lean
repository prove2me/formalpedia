-- Prove2me | Theorems.hex_97.hex_12.Thm_GlobalTheory_LatSign_alV_eq
-- name    : GlobalTheory.LatSign.alV_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T13:58:57.275395+00:00
-- url     : https://prove2.me/theorems/97124f09-7950-50f3-aac5-3fcf6737b56b
-- title:
--   Lat Sign: al V eq
-- statement:
--   The Lat Sign construction uses the al V eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/HeisenbergFixesLatticeVacuumPeriodLattice.lean#L191-L217
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/HeisenbergFixesLatticeVacuumPeriodLattice.lean#L191-L217

import Mathlib
import Definitions.hex_dd.hex_88.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SplitPart
import Definitions.hex_93.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntSubIsLattice
import Definitions.hex_01.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinTensAlgebraMap
import Definitions.hex_5a.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergFixesLatticeVacuumPeriodLattice
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_15.hex_bf.Thm_Formalism_FourierDecayAlt_P_AnisotropicColumnSums_gram
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_56.hex_36.Thm_Formalism_FourierDecayAlt_P_CapelliTwoByTwo_gram
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_ad.hex_27.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_pi
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Forms Formalism.L2.Ker Formalism.UG
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.MixPer GlobalTheory.Core.Rk GlobalTheory.AdForm
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.LatSign
variable {D : D7}
open GlobalTheory.LatVac GlobalTheory.VacSign

theorem GlobalTheory.LatSign.alV_eq (S T : HSp D) (hS1 : S.gram = 1) (hT1 : T.gram = 1) (δ : ℂ) (sc : ℝ)
    (hsc : sc * ‖δ‖ ^ 2 = 2 * (Real.sqrt D.host.d)⁻¹)
    (hxi : ∀ τ, tauE D τ D.host.xi0 = Complex.I * ((Real.sqrt D.host.d)⁻¹ : ℝ)) (w : D.host.E)
    (hw : D.host.xi0 * star w = (D.host.xi0 + 1) / 2) (γ : Matrix (Fin T.rank) (Fin S.rank) D.host.E) :
    alV D.host.d sc (embH (tauE D) δ (Matrix.toLin' γ)) =
      Complex.exp (Real.pi * Complex.I * ((Algebra.trace ℚ D.host.E (D.host.xi0 * hRat S T γ (w • γ)) : ℚ) : ℂ)) := by sorry
