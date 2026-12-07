-- Prove2me | Theorems.hex_60.hex_77.Thm_GlobalTheory_PlaneLeviExt_levi_cols
-- name    : GlobalTheory.PlaneLeviExt.levi_cols
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:50:11.521584+00:00
-- url     : https://prove2.me/theorems/6077dea5-d778-5226-a2b3-e58a8f940b11
-- title:
--   Plane Levi Ext: levi cols
-- statement:
--   The Plane Levi Ext construction uses the levi cols property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniqueLeviElement.lean#L200-L216
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniqueLeviElement.lean#L200-L216

import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_02.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueLeviElement
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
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
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.PlaneLeviExt
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {d d₁ : ℕ}
variable {hd : d = d₁ + 2} {H' : Plane E d d₁}

theorem GlobalTheory.PlaneLeviExt.levi_cols (m : Matrix (Fin d) (Fin d) (AE F E)) (g : Matrix (Fin d₁) (Fin d₁) (AE F E)) :
    m * incM F (frame H') = incM F (frame H') * blk g ↔
      (m *ᵥ incV F H'.x = incV F H'.x ∧ m *ᵥ incV F H'.y = incV F H'.y) ∧ m * incM F H'.ι = incM F H'.ι * g := by sorry
