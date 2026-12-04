-- Prove2me | Theorems.hex_91.hex_6d.Thm_P2M_Formalism_BasicNotions_Examples__NZ_formsN_ipC_ba92c2968293
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_formsN_ipC_ba92c2968293
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:01:09.235346+00:00
-- url     : https://prove2.me/theorems/916d6935-aa22-541f-ac0e-9ca53c7694ce
-- title:
--   P2 M Formalism Basic Notions Examples  NZ forms N ip C ba92c2968293: P2 M Formalism Basic Notions Examples  NZ forms N ip C ba92c2968293
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ forms N ip C ba92c2968293 construction uses the P2 M Formalism Basic Notions Examples  NZ forms N ip C ba92c2968293 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZColC.lean#L275-L280
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZColC.lean#L275-L280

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

theorem P2M_Formalism_BasicNotions_Examples__NZ_formsN_ipC_ba92c2968293 (i : ℕ) (φ ψ : FK (K.cls i)) :
    (formsN hc K T Dst hD du hdu Gam hG Mt per embLL Pl hTau).ipC i φ ψ = ipS (K.cls i) φ ψ := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«formsN_ipC» := P2M_Formalism_BasicNotions_Examples__NZ_formsN_ipC_ba92c2968293
