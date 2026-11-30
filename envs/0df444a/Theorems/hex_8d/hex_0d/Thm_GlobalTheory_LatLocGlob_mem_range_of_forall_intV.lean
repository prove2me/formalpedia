-- Prove2me | Theorems.hex_8d.hex_0d.Thm_GlobalTheory_LatLocGlob_mem_range_of_forall_intV
-- name    : GlobalTheory.LatLocGlob.mem_range_of_forall_intV
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T00:26:31.313916+00:00
-- url     : https://prove2.me/theorems/8d0dcb35-5691-523a-a268-6441fe7a0e6f
-- title:
--   Lat Loc Glob: mem range of forall int V
-- statement:
--   The Lat Loc Glob construction uses the mem range of forall int V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/AdelicLatticeCompletionLocalGlobal.lean#L55-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/AdelicLatticeCompletionLocalGlobal.lean#L55-L80

import Mathlib
import Definitions.hex_42.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_OverLatticeIffSelfDualOverBase
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_ec.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsGeneratorsMemCompletedLatticeIffStatement
import Definitions.hex_a3.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AdelicLatticeCompletionLocalGlobal
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions GlobalTheory.IndefiniteRowSideFullHecke.SplittingProjection
open scoped TensorProduct
open GlobalTheory GlobalTheory.LatLocGlob
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {k : ℕ}

theorem GlobalTheory.LatLocGlob.mem_range_of_forall_intV (a : E)
    (ha : ∀ v : HeightOneSpectrum (𝓞 F), inclE (F := F) (v.adicCompletion F) a ∈ intV E v) :
    a ∈ (algebraMap (𝓞 E) E).range := by sorry
