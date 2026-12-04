-- Prove2me | Theorems.hex_c0.hex_0c.Thm_P2M_Formalism_BasicNotions_Examples__NZ_formsN_ramSub_9af89a0689b6
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_formsN_ramSub_9af89a0689b6
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:01:15.839673+00:00
-- url     : https://prove2.me/theorems/c00cb9a4-4042-5a82-9dc3-c3ae7998a309
-- title:
--   P2 M Formalism Basic Notions Examples  NZ forms N ram Sub 9af89a0689b6: P2 M Formalism Basic Notions Examples  NZ forms N ram Sub 9af89a0689b6
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ forms N ram Sub 9af89a0689b6 construction uses the P2 M Formalism Basic Notions Examples  NZ forms N ram Sub 9af89a0689b6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZColC.lean#L282-L286
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZColC.lean#L282-L286

import Definitions.hex_01.hex_de.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ClassRecordRowDimensionZero
import Definitions.hex_d3.hex_20.Def_Formalism_LocalRingCardinality_SpanPowerMembership_TrivialColumnsRamifiedTop
import Definitions.hex_5c.hex_c4.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZColC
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.ND
variable {R : Ranks} {Tau : Type} [Fintype Tau] (hc : Tau → HCParam R) (K : ClsPkg) (T : ℕ) [hT : Fact T.Prime]
  (Dst : ℝ) (hD : 0 < Dst) (du : ℕ) (hdu : 0 < du) (Gam : ℝ) (hG : 1 < Gam)
  (Mt : Type) [AddCommGroup Mt] [Module ℂ Mt] (per : FK (K.cls R.m) →ₗ[ℂ] Mt →ₗ[ℂ] ℂ)
  {LL : Type} [Field LL] [NumberField LL] [StarRing LL] (embLL : LL →+* ℂ)
  (Pl : Rows.Places LL) (hTau : Fintype.card Tau = R.f)

theorem P2M_Formalism_BasicNotions_Examples__NZ_formsN_ramSub_9af89a0689b6 (hT2 : T ≠ 2) :
    (formsN hc K T Dst hD du hdu Gam hG Mt per embLL Pl hTau).ramSub = ⊤ := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«formsN_ramSub» := P2M_Formalism_BasicNotions_Examples__NZ_formsN_ramSub_9af89a0689b6
