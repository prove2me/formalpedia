-- Prove2me | Theorems.hex_7a.hex_08.Thm_GlobalTheory_LatticeIndex_HasMax_mul
-- name    : GlobalTheory.LatticeIndex.HasMax.mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T05:00:16.448051+00:00
-- url     : https://prove2.me/theorems/7a081285-3e55-54b7-bd8a-19822709af7e
-- title:
--   Has Max: mul
-- statement:
--   The Has Max construction uses the mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/IndexRangeMatrix.lean#L209-L217
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/IndexRangeMatrix.lean#L209-L217

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_24.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IndexRangeMatrix
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_80.hex_f4.Thm_GlobalTheory_FamGerm_Pt1_Transl_mul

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
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.PlaceInt
open GlobalTheory GlobalTheory.LatticeIndex
variable {R K Γ : Type} [CommRing R] [Field K] [Algebra R K] [LinearOrderedCommGroupWithZero Γ] (w : Valuation K Γ)
variable {w}

theorem GlobalTheory.LatticeIndex.HasMax.mul {I J : Submodule R K} {x y : Γ} (h : HasMax w I x) (h' : HasMax w J y) :
    HasMax w (I * J) (x * y) := by sorry
