-- Prove2me | Theorems.hex_6d.hex_1c.Thm_GlobalTheory_SkewDblIwasawa_exists_imaginary
-- name    : GlobalTheory.SkewDblIwasawa.exists_imaginary
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:07:39.074485+00:00
-- url     : https://prove2.me/theorems/6d1cc4c5-3a5b-5f5b-b0d1-64a2084331c3
-- title:
--   Skew Dbl Iwasawa: exists imaginary
-- statement:
--   The Skew Dbl Iwasawa construction uses the exists imaginary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCartanBasisDoubledGram.lean#L18-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCartanBasisDoubledGram.lean#L18-L34

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_44.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAut
import Definitions.hex_ba.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegFamOfContinuousAt
import Definitions.hex_75.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactAndIwasawaOf
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Definitions.hex_14.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasIwasawaOfSmul
import Definitions.hex_26.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCartanBasisDoubledGram
import Theorems.hex_f1.hex_c9.Thm_GlobalTheory_SmoothForms_Short_exists_imaginary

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
open GlobalTheory.Doubling GlobalTheory.ThK.DblKer
open GlobalTheory.SkewDblIwasawa
noncomputable section
open GlobalTheory GlobalTheory.SkewDblIwasawa

theorem GlobalTheory.SkewDblIwasawa.exists_imaginary {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {σ : E →ₐ[F] E} (hcm : IsCMExt F E σ) : ∃ δ : E, δ ≠ 0 ∧ σ δ = -δ := by sorry
