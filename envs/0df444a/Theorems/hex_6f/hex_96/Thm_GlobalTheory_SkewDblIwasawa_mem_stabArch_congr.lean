-- Prove2me | Theorems.hex_6f.hex_96.Thm_GlobalTheory_SkewDblIwasawa_mem_stabArch_congr
-- name    : GlobalTheory.SkewDblIwasawa.mem_stabArch_congr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:09:53.576768+00:00
-- url     : https://prove2.me/theorems/6f968c8d-60ec-5634-a20e-9b8de13a53d3
-- title:
--   Skew Dbl Iwasawa: mem stab Arch congr
-- statement:
--   The Skew Dbl Iwasawa construction uses the mem stab Arch congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCartanBasisDoubledGram.lean#L70-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCartanBasisDoubledGram.lean#L70-L75

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_44.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAut
import Definitions.hex_ba.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegFamOfContinuousAt
import Definitions.hex_75.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactAndIwasawaOf
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Definitions.hex_14.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasIwasawaOfSmul
import Definitions.hex_26.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCartanBasisDoubledGram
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

theorem GlobalTheory.SkewDblIwasawa.mem_stabArch_congr {F E : Type} [Field F] [Field E] [Algebra F E] (σ : E →ₐ[F] E) {m : ℕ}
    {Q Q' : Matrix (Fin m) (Fin m) E} (w : InfinitePlace F) (b : GL (Fin m) (w.Completion ⊗[F] E))
    {k : GArch σ Q w} {k' : GArch σ Q' w}
    (e : GlobalTheory.AdelicU.matHom w.Completion σ Q k = GlobalTheory.AdelicU.matHom w.Completion σ Q' k') :
    k ∈ stabArch σ Q w b ↔ k' ∈ stabArch σ Q' w b := by sorry
