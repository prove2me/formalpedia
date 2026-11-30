-- Prove2me | Theorems.hex_ba.hex_ca.Thm_P2M_Formalism_BasicNotions_Examples__Ur_ext_gen_201822869e22
-- name    : P2M_Formalism_BasicNotions_Examples__Ur_ext_gen_201822869e22
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:23:28.820885+00:00
-- url     : https://prove2.me/theorems/baca66d9-38ce-43e9-80bc-f6f78c92ebdb
-- title:
--   P2 M Formalism Basic Notions Examples  Ur ext gen 201822869e22: P2 M Formalism Basic Notions Examples  Ur ext gen 201822869e22
-- statement:
--   The P2 M Formalism Basic Notions Examples  Ur ext gen 201822869e22 construction uses the P2 M Formalism Basic Notions Examples  Ur ext gen 201822869e22 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/UrRing.lean#L302-L319
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/UrRing.lean#L302-L319

import Mathlib
import Definitions.hex_3f.hex_90.Def_Formalism_LocalRingCardinality_SpanPowerMembership_UrRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.Ur
open Polynomial IsLocalRing
variable {C : Type} [NontriviallyNormedField C] [IsUltrametricDist C]
variable (M : Subfield C)
variable {M} {π : C} (hπ : π ∈ M) (h0 : π ≠ 0) (h1 : ‖π‖ < 1) (hD : Disc M π)
variable (M) (ζ : C)
variable {M}

theorem P2M_Formalism_BasicNotions_Examples__Ur_ext_gen_201822869e22 (hζ : IsIntegral M ζ) (z : ball (ext M ζ)) (hz : (z : C) = ζ)
    (x : FractionRing (ball (ext M ζ))) : ∃ p : (ball M)[X], ∃ d : ball M, d ≠ 0 ∧
    x * algebraMap (ball (ext M ζ)) _ (algebraMap (ball M) (ball (ext M ζ)) d) =
      algebraMap (ball (ext M ζ)) _ (aeval z p) := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«Ur».«ext_gen» := P2M_Formalism_BasicNotions_Examples__Ur_ext_gen_201822869e22
