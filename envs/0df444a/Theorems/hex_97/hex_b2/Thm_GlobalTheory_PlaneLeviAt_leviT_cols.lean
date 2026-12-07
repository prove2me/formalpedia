-- Prove2me | Theorems.hex_97.hex_b2.Thm_GlobalTheory_PlaneLeviAt_leviT_cols
-- name    : GlobalTheory.PlaneLeviAt.leviT_cols
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:13:59.35665+00:00
-- url     : https://prove2.me/theorems/97b2eb60-736e-50d2-92c4-45a7dc8745b2
-- title:
--   Plane Levi At: levi T cols
-- statement:
--   The Plane Levi At construction uses the levi T cols property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryLocalTorusFactorization.lean#L121-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryLocalTorusFactorization.lean#L121-L136

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8d.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAtAlt
import Definitions.hex_02.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueLeviElement
import Definitions.hex_26.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviElementTorusPart
import Definitions.hex_b3.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLocalTorusFactorization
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.PlaneLeviAt
open GlobalTheory.PlaneLeviExt
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {d d₁ : ℕ} {hd : d = d₁ + 2} {H' : Plane E d d₁}

theorem GlobalTheory.PlaneLeviAt.leviT_cols (σ : E →ₐ[F] E) (m : Matrix (Fin d) (Fin d) (AE F E)) (t : (AE F E)ˣ) (g : Matrix (Fin d₁) (Fin d₁) (AE F E))
    (h : m * incM F (frame H') = incM F (frame H') * blkT σ t g) :
    m *ᵥ incV F H'.x = t.1 • incV F H'.x ∧ m *ᵥ incV F H'.y = cA σ (t⁻¹).1 • incV F H'.y ∧
      m * incM F H'.ι = incM F H'.ι * g := by sorry
