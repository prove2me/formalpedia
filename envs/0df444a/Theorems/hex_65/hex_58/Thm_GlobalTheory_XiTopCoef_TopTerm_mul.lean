-- Prove2me | Theorems.hex_65.hex_58.Thm_GlobalTheory_XiTopCoef_TopTerm_mul
-- name    : GlobalTheory.XiTopCoef.TopTerm.mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T13:33:18.46708+00:00
-- url     : https://prove2.me/theorems/65585a41-c060-59d9-8359-25c444e23d1b
-- title:
--   Top Term: mul
-- statement:
--   The Top Term construction uses the mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/WeightedLeadingTermSplitZMinor.lean#L27-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/WeightedLeadingTermSplitZMinor.lean#L27-L49

import Mathlib
import Definitions.hex_ad.hex_cb.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_InterlacingEquivariance
import Definitions.hex_b4.hex_65.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SplitLastBlockActX
import Definitions.hex_fa.hex_74.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WeightedLeadingTermSplitZMinor
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col GlobalTheory.IndefiniteRowSideFullHecke.InterlacingEquivariance GlobalTheory.BranchFormula
noncomputable section
open GlobalTheory GlobalTheory.XiTopCoef
variable {σ A : Type} [CommRing A] (w : σ → ℕ)
variable {w}

theorem GlobalTheory.XiTopCoef.TopTerm.mul {f g : MvPolynomial σ A} {d e : σ →₀ ℕ} {c c' : A} (hf : TopTerm w f d c) (hg : TopTerm w g e c') :
    TopTerm w (f * g) (d + e) (c * c') := by sorry
