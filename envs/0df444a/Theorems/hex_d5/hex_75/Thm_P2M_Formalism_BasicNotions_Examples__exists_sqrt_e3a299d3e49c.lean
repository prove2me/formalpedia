-- Prove2me | Theorems.hex_d5.hex_75.Thm_P2M_Formalism_BasicNotions_Examples__exists_sqrt_e3a299d3e49c
-- name    : P2M_Formalism_BasicNotions_Examples__exists_sqrt_e3a299d3e49c
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T07:01:42.268773+00:00
-- url     : https://prove2.me/theorems/d5759f25-a0c0-5c63-8ec4-f6c236555a9f
-- title:
--   P2 M Formalism Basic Notions Examples  exists sqrt e3a299d3e49c: P2 M Formalism Basic Notions Examples  exists sqrt e3a299d3e49c
-- statement:
--   The P2 M Formalism Basic Notions Examples  exists sqrt e3a299d3e49c construction uses the P2 M Formalism Basic Notions Examples  exists sqrt e3a299d3e49c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/LocAtB.lean#L221-L289
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/LocAtB.lean#L221-L289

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

theorem P2M_Formalism_BasicNotions_Examples__exists_sqrt_e3a299d3e49c (g d : ℕ) (hg : g.Prime) (hg2 : g ≠ 2) (hgv : (g : 𝓞 F) ∈ v.asIdeal)
    (hj : jacobiSym (-(d : ℤ)) g = 1) : ∃ r : v.adicCompletion F, r ^ 2 = -(d : v.adicCompletion F) := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«exists_sqrt» := P2M_Formalism_BasicNotions_Examples__exists_sqrt_e3a299d3e49c
