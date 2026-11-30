-- Prove2me | Theorems.hex_5e.hex_60.Thm_Formalism_BasicNotions_FBC_length_span_quot
-- name    : Formalism.BasicNotions.FBC.length_span_quot
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T16:29:32.311045+00:00
-- url     : https://prove2.me/theorems/5e608fde-c31e-45c9-b9a2-ef9d9b06b231
-- title:
--   FBC: length span quot
-- statement:
--   The FBC construction uses the length span quot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/Lemmas.lean#L226-L268
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/Lemmas.lean#L226-L268

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_d2.hex_71.Def_Formalism_LocalRingCardinality_DataLatDefs
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_77.hex_9f.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_Rerealize
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField
noncomputable section
open Formalism Formalism.BasicNotions
open Formalism.BasicNotions.FBC
open TensorProduct IsLocalRing

theorem Formalism.BasicNotions.FBC.length_span_quot {A : Type*} [CommRing A] (O : Type*) [CommRing O] [Algebra A O]
    {V W : Type*} [AddCommGroup V] [Module A V] [AddCommGroup W] [Module A W] [Module O W]
    [IsScalarTower A O W] (φ : V →ₗ[A] W) (N M : Submodule A V) (hNM : N ≤ M)
    (hinj : Function.Injective ((φ ∘ₗ M.subtype).liftBaseChange O)) :
    Module.length O (↥(Submodule.span O (φ '' (M : Set V))) ⧸
        (Submodule.span O (φ '' (N : Set V))).comap (Submodule.span O (φ '' (M : Set V))).subtype) =
      Module.length O (O ⊗[A] (↥M ⧸ N.comap M.subtype)) := by sorry
