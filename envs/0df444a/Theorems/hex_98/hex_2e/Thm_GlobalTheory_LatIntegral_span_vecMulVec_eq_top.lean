-- Prove2me | Theorems.hex_98.hex_2e.Thm_GlobalTheory_LatIntegral_span_vecMulVec_eq_top
-- name    : GlobalTheory.LatIntegral.span_vecMulVec_eq_top
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:31:40.700874+00:00
-- url     : https://prove2.me/theorems/982e72d3-5c5b-5ace-9e20-78f4b7df9f13
-- title:
--   Lat Integral: span vec Mul Vec eq top
-- statement:
--   The Lat Integral construction uses the span vec Mul Vec eq top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeAtPlaceIntegralAlmostAll.lean#L110-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeAtPlaceIntegralAlmostAll.lean#L110-L165

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_cd.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExists
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_1b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtVAtStable
import Definitions.hex_e7.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyTwoNotMem
import Definitions.hex_37.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorLatticeAtFinitePlaceEqIntegralSpanGenerato
import Definitions.hex_a5.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeAtPlaceIntegralAlmostAll
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.LatIntegral

theorem GlobalTheory.LatIntegral.span_vecMulVec_eq_top : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n d : ℕ}
    (L : Submodule (𝓞 E) (Fin n → E)) (L' : Submodule (𝓞 E) (Fin d → E)), L.IsLattice E → L'.IsLattice E →
    Submodule.span F {z : Matrix (Fin n) (Fin d) E | ∃ x ∈ L, ∃ y ∈ L', z = Matrix.vecMulVec x y} = ⊤ := by sorry
