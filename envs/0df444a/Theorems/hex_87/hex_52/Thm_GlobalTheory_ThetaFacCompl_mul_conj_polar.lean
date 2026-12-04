-- Prove2me | Theorems.hex_87.hex_52.Thm_GlobalTheory_ThetaFacCompl_mul_conj_polar
-- name    : GlobalTheory.ThetaFacCompl.mul_conj_polar
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T11:12:52.08177+00:00
-- url     : https://prove2.me/theorems/87526705-cf8f-5533-90c7-741d8594be98
-- title:
--   Theta Fac Compl: mul conj polar
-- statement:
--   The Theta Fac Compl construction uses the mul conj polar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOfMemSpanImage.lean#L162-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOfMemSpanImage.lean#L162-L166

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_00.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOfMemSpanImage
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThetaFacCompl
open scoped ComplexConjugate
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n d : ℕ} {Y : Spc F E n} {W : Spc F E d}

theorem GlobalTheory.ThetaFacCompl.mul_conj_polar (z w : ℂ) :
    z * conj w = ((‖z + w‖ ^ 2 : ℝ) - (‖z + (-1 : ℂ) * w‖ ^ 2 : ℝ) + Complex.I * (‖z + Complex.I * w‖ ^ 2 : ℝ)
      - Complex.I * (‖z + (-Complex.I) * w‖ ^ 2 : ℝ)) / 4 := by sorry
