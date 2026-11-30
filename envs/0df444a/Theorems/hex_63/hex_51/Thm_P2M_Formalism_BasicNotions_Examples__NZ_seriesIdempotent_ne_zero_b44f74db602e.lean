-- Prove2me | Theorems.hex_63.hex_51.Thm_P2M_Formalism_BasicNotions_Examples__NZ_seriesIdempotent_ne_zero_b44f74db602e
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_seriesIdempotent_ne_zero_b44f74db602e
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T07:55:44.179147+00:00
-- url     : https://prove2.me/theorems/6351f447-0b64-5981-b475-bd3aa6e5a40d
-- title:
--   P2 M Formalism Basic Notions Examples  NZ series Idempotent ne zero b44f74db602e: P2 M Formalism Basic Notions Examples  NZ series Idempotent ne zero b44f74db602e
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ series Idempotent ne zero b44f74db602e construction uses the P2 M Formalism Basic Notions Examples  NZ series Idempotent ne zero b44f74db602e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZTypeE.lean#L66-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZTypeE.lean#L66-L85

import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_6f.hex_90.Def_Formalism_CyclotomicNorms_NonsquarefreeBounds_NonsquarefreeMonicBoundHolds
import Definitions.hex_5d.hex_bf.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZTypeD
import Definitions.hex_d3.hex_20.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZTypeE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open Polynomial Formalism.CyclotomicNorms NumberField IsDedekindDomain
variable {R : Ranks} {H : Host R}
attribute [local instance] neZero_g fact_g Classical.propDecidable
variable {what₂ : Rows.Data R} (N : NData R H what₂)
variable {K : Type} [Field K]
variable (es : ∀ k, (ZMod (H.g k))[X] → MonoidAlgebra K (GL (Fin R.r) (ZMod (H.g k))))
  (hidem : ∀ k f, es k f * es k f = es k f) (hcen : ∀ k f a, es k f * a = a * es k f)
  (horth : ∀ k f f', f ≠ f' → es k f * es k f' = 0)
include hidem horth

theorem P2M_Formalism_BasicNotions_Examples__NZ_seriesIdempotent_ne_zero_b44f74db602e (f : ∀ k, N.PlG k → (ZMod (H.g k))[X]) (hf : GoodT N f) (hne : ∀ k v, es k (f k v) ≠ 0) :
    e0F N es ≠ 0 := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«seriesIdempotent_ne_zero» := P2M_Formalism_BasicNotions_Examples__NZ_seriesIdempotent_ne_zero_b44f74db602e
