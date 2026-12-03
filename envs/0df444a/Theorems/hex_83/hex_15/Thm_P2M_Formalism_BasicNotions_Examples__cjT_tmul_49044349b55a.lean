-- Prove2me | Theorems.hex_83.hex_15.Thm_P2M_Formalism_BasicNotions_Examples__cjT_tmul_49044349b55a
-- name    : P2M_Formalism_BasicNotions_Examples__cjT_tmul_49044349b55a
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T07:01:46.038325+00:00
-- url     : https://prove2.me/theorems/8315c6d1-daaf-5f3a-8c23-d4e4e17b25fb
-- title:
--   P2 M Formalism Basic Notions Examples  cj T tmul 49044349b55a: P2 M Formalism Basic Notions Examples  cj T tmul 49044349b55a
-- statement:
--   The P2 M Formalism Basic Notions Examples  cj T tmul 49044349b55a construction uses the P2 M Formalism Basic Notions Examples  cj T tmul 49044349b55a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/LocAtB.lean#L51-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/LocAtB.lean#L51-L51

import Definitions.hex_6e.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PsiEDef
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_e0.hex_ad.Def_Formalism_LocalRingCardinality_SpanPowerMembership_LocAtA
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_ca.hex_55.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Places
import Definitions.hex_10.hex_d5.Def_Formalism_LocalRingCardinality_SpanPowerMembership_LocAtB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂
open NumberField IsDedekindDomain HeightOneSpectrum WithZero ValuativeRel Formalism.MainNotions.S.Loc
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (sig : E →ₐ[F] E) (hsig : ∀ x, sig (sig x) = x) (h2 : Module.finrank F E = 2)
  (v : HeightOneSpectrum (𝓞 F))

theorem P2M_Formalism_BasicNotions_Examples__cjT_tmul_49044349b55a (a : v.adicCompletion F) (x : E) : cjT sig hsig v (a ⊗ₜ x) = a ⊗ₜ sig x := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«cjT_tmul» := P2M_Formalism_BasicNotions_Examples__cjT_tmul_49044349b55a
