-- Prove2me | Theorems.hex_8b.hex_d5.Thm_GlobalTheory_FinInclSmall_mul_mem_intSums
-- name    : GlobalTheory.FinInclSmall.mul_mem_intSums
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:26:19.962094+00:00
-- url     : https://prove2.me/theorems/8bd5ca40-9a1d-516e-91e0-d62156e724c8
-- title:
--   Fin Incl Small: mul mem int Sums
-- statement:
--   The Fin Incl Small construction uses the mul mem int Sums property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteAdeleIntegersScaleSmall.lean#L35-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteAdeleIntegersScaleSmall.lean#L35-L52

import Mathlib
import Definitions.hex_51.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CombineApply
import Definitions.hex_f0.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchPartFinIncl
import Definitions.hex_e3.hex_51.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FundamentalEquivalence_FundamentalContinuity_AdelicIsomorphismStatement
import Definitions.hex_fc.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAdeleIntegersScaleSmall
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped Matrix TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.FinInclSmall
variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.FinInclSmall.mul_mem_intSums {x y : E ⊗[F] FiniteAdeleRing (𝓞 F) F}
    (hx : x ∈ AddSubgroup.closure {x | ∃ o : 𝓞 E, ∃ a ∈ Formalism.UG.intAd F, x = (o : E) ⊗ₜ[F] a})
    (hy : y ∈ AddSubgroup.closure {x | ∃ o : 𝓞 E, ∃ a ∈ Formalism.UG.intAd F, x = (o : E) ⊗ₜ[F] a}) :
    x * y ∈ AddSubgroup.closure {x | ∃ o : 𝓞 E, ∃ a ∈ Formalism.UG.intAd F, x = (o : E) ⊗ₜ[F] a} := by sorry
