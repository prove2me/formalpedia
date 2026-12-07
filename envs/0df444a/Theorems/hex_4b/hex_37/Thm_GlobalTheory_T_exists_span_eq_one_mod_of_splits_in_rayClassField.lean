-- Prove2me | Theorems.hex_4b.hex_37.Thm_GlobalTheory_T_exists_span_eq_one_mod_of_splits_in_rayClassField
-- name    : GlobalTheory.T.exists_span_eq_one_mod_of_splits_in_rayClassField
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:05:00.19966+00:00
-- url     : https://prove2.me/theorems/4b3791ed-6f6e-5be8-9bf9-d9638360c6f4
-- title:
--   T: exists span eq one mod of splits in ray Class Field
-- statement:
--   The T construction uses the exists span eq one mod of splits in ray Class Field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsSpanEqOneModOfSplitsInRayClassFieldStatement.lean#L12-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsSpanEqOneModOfSplitsInRayClassFieldStatement.lean#L12-L16

import Mathlib
import Definitions.hex_4d.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSpanEqOneModOfSplitsInRayClassField
import Mathlib
import Definitions.hex_2d.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ConcreteTwistFrameExtraExcludedOverSmallPrimes
import Definitions.hex_eb.hex_9b.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_NonemptyAlgHomOfIsRayOfDvd
import Definitions.hex_df.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOfFinOrderFbar
import Definitions.hex_1a.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NotDvdDiscrIffRamificationIdx
import Definitions.hex_46.hex_05.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_LeOfFiniteSplitNotSplitBauer
import Definitions.hex_ef.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSpanEqOneModOfSplitsInRayClassFieldStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.L2.NT Formalism.L2.TwC GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_span_eq_one_mod_of_splits_in_rayClassField : ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] (𝔮 : Ideal (𝓞 K)),
    GlobalTheory.Mem.Fld.IsRayField K L 𝔮 → ∀ 𝔭 : HeightOneSpectrum (𝓞 K), ¬ 𝔭.asIdeal ∣ 𝔮 →
      (𝔭.asIdeal.primesOver (𝓞 L)).ncard = Module.finrank K L →
        ∃ π : 𝓞 K, 𝔭.asIdeal = Ideal.span {π} ∧ π - 1 ∈ 𝔮 := by sorry
