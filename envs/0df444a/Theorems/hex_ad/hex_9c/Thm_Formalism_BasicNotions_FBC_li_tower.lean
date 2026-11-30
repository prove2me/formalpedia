-- Prove2me | Theorems.hex_ad.hex_9c.Thm_Formalism_BasicNotions_FBC_li_tower
-- name    : Formalism.BasicNotions.FBC.li_tower
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T11:30:50.230162+00:00
-- url     : https://prove2.me/theorems/ad9ca843-8895-5518-801a-07bb7737cc7b
-- title:
--   FBC: li tower
-- statement:
--   The FBC construction uses the li tower property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/Lemmas.lean#L346-L366
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/Lemmas.lean#L346-L366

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
variable {A K O Kf V W ι : Type*} [CommRing A] [IsDomain A] [Field K] [Algebra A K]
    [IsFractionRing A K] [CommRing O] [Algebra A O] [Field Kf] [Algebra O Kf] [Algebra K Kf]
    [Algebra A Kf] [IsScalarTower A O Kf] [IsScalarTower A K Kf]
    [AddCommGroup V] [Module K V] [Module A V] [IsScalarTower A K V]
    [AddCommGroup W] [Module Kf W] [Module O W] [IsScalarTower O Kf W] [Module K W] [IsScalarTower K Kf W]
    [Module A W] [IsScalarTower A O W] [IsScalarTower A K W] [IsScalarTower A Kf W]
omit [CommRing A] [IsDomain A] [Algebra A K] [IsFractionRing A K] [CommRing O] [Algebra A O] [Algebra O Kf] [Algebra A Kf]
  [IsScalarTower A O Kf] [IsScalarTower A K Kf] [Module A V] [IsScalarTower A K V] [Module O W] [IsScalarTower O Kf W]
  [Module A W] [IsScalarTower A O W] [IsScalarTower A K W] [IsScalarTower A Kf W]

theorem Formalism.BasicNotions.FBC.li_tower {ι' : Type*} (φ : V →ₗ[K] W) (b : Basis ι K V) (hb : LinearIndependent Kf (φ ∘ b))
    (e : ι' → V) (he : LinearIndependent K e) : LinearIndependent Kf (φ ∘ e) := by sorry
