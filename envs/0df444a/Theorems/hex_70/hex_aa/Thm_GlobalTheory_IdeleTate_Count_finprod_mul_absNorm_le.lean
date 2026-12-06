-- Prove2me | Theorems.hex_70.hex_aa.Thm_GlobalTheory_IdeleTate_Count_finprod_mul_absNorm_le
-- name    : GlobalTheory.IdeleTate.Count.finprod_mul_absNorm_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:57:22.822213+00:00
-- url     : https://prove2.me/theorems/70aaca7f-34e6-58cd-8066-0518d2813fd2
-- title:
--   Count: finprod mul abs Norm le
-- statement:
--   The Count construction uses the finprod mul abs Norm le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdeleCosetRepresentativesSummable.lean#L22-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdeleCosetRepresentativesSummable.lean#L22-L53

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_d0.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DecayNonneg
import Definitions.hex_e5.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsInfEqOne
import Definitions.hex_26.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IntegralFiniteAdeleCompactClosedMultiples
import Definitions.hex_b7.hex_d8.Def_ReciprocityTheory_Chebotarev_EulerSum
import Definitions.hex_ac.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleCosetRepresentativesSummable
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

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
open GlobalTheory GlobalTheory.IdeleTate GlobalTheory.IdeleTate.Count
open GlobalTheory.Doubling GlobalTheory.IdeleDecay

theorem GlobalTheory.IdeleTate.Count.finprod_mul_absNorm_le {F : Type} [Field F] [NumberField F] (I : Ideal (𝓞 F)) (hI : I ≠ ⊥)
    (f : HeightOneSpectrum (𝓞 F) → ℝ≥0) (hf : (Function.mulSupport f).Finite)
    (h : ∀ v, ∃ t ∈ I, f v ≤ ‖algebraMap F (Fv F v) (algebraMap (𝓞 F) F t)‖₊) :
    (∏ᶠ v, f v) * (Ideal.absNorm I : ℝ≥0) ≤ 1 := by sorry
