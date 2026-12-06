-- Prove2me | Theorems.hex_86.hex_4c.Thm_GroundTheory_Automorphic_mem_range_finiteLocalNorm_of_eq_norm
-- name    : GroundTheory.Automorphic.mem_range_finiteLocalNorm_of_eq_norm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:19:39.610693+00:00
-- url     : https://prove2.me/theorems/864c32e7-a13e-551a-ab2a-5434e8d306be
-- title:
--   Automorphic: mem range finite Local Norm of eq norm
-- statement:
--   The Automorphic construction uses the mem range finite Local Norm of eq norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HermitianExistenceSymbol.lean#L34-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HermitianExistenceSymbol.lean#L34-L48

import Mathlib
import Definitions.hex_5d.hex_76.Def_GroundTheory_AutomorphicForms_HermitianExistence
import Definitions.hex_5d.hex_d6.Def_GroundTheory_GlobalFields_GlobalReciprocity_General
import Definitions.hex_7a.hex_0d.Def_GroundTheory_GlobalFields_IdeleGroups_LocalConditionIndex
import Definitions.hex_df.hex_e4.Def_GroundTheory_GlobalFields_IdeleGroups_LocalNormGroups
import Definitions.hex_1d.hex_d4.Def_GroundTheory_GlobalFields_SemilocalAlgebras_Finite
import Definitions.hex_0f.hex_09.Def_GroundTheory_GlobalFields_SemilocalAlgebras_NormTrace
import Definitions.hex_dd.hex_9e.Def_GroundTheory_GlobalFields_SemilocalAlgebras_Infinite
import Definitions.hex_d4.hex_f6.Def_GroundTheory_AutomorphicForms_HermitianExistenceSymbol
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open Module Matrix TensorProduct NumberField IsDedekindDomain GroundTheory.Global GroundTheory.Global.IdeleGroup
open GroundTheory.Global.SemiLocal
open scoped NumberField.LiesOver
variable {K : Type*} [Field K] [NumberField K] (L : Type*) [Field L] [NumberField L] [Algebra K L]

theorem GroundTheory.Automorphic.mem_range_finiteLocalNorm_of_eq_norm (v : HeightOneSpectrum (𝓞 K))
    (x : (v.adicCompletion K)ˣ) (z : v.adicCompletion K ⊗[K] L)
    (hz : (x : v.adicCompletion K) = Algebra.norm (v.adicCompletion K) z) :
    x ∈ (IdeleNorm.finiteLocalNorm L v).range := by sorry
