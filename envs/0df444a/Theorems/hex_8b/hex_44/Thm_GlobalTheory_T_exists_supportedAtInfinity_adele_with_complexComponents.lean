-- Prove2me | Theorems.hex_8b.hex_44.Thm_GlobalTheory_T_exists_supportedAtInfinity_adele_with_complexComponents
-- name    : GlobalTheory.T.exists_supportedAtInfinity_adele_with_complexComponents
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:06:00.237519+00:00
-- url     : https://prove2.me/theorems/8b446f17-2a2a-54ef-a633-5df0d25d5e79
-- title:
--   T: exists supported At Infinity adele with complex Components
-- statement:
--   The T construction uses the exists supported At Infinity adele with complex Components property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSupportedAtInfinityAdeleWithComplexComponeStatement.lean#L12-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSupportedAtInfinityAdeleWithComplexComponeStatement.lean#L12-L15

import Mathlib
import Definitions.hex_4d.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSupportedAtInfinityAdeleWithComplexCompone
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_fb.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartanInvolutionConjOfPosDef
import Definitions.hex_1f.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasisAdaptedToCartanInvolution
import Definitions.hex_fa.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSupportedAtInfinityAdeleWithComplexComponeStatement
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_supportedAtInfinity_adele_with_complexComponents : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E),
    IsCMExt F E σ → ∀ (emb : ∀ w : InfinitePlace F, EmbOver E w) (f : InfinitePlace F → ℂ),
    ∃ z : AE F E, At (evI F) z ∧ ∀ w, piInf (emb w) z = f w := by sorry
