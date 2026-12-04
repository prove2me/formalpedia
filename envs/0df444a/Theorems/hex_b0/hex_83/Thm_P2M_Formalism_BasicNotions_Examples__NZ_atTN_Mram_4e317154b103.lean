-- Prove2me | Theorems.hex_b0.hex_83.Thm_P2M_Formalism_BasicNotions_Examples__NZ_atTN_Mram_4e317154b103
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_atTN_Mram_4e317154b103
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T09:55:51.084759+00:00
-- url     : https://prove2.me/theorems/b0834184-c618-5f19-afac-8ae850c1778c
-- title:
--   P2 M Formalism Basic Notions Examples  NZ at TN Mram 4e317154b103: P2 M Formalism Basic Notions Examples  NZ at TN Mram 4e317154b103
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ at TN Mram 4e317154b103 construction uses the P2 M Formalism Basic Notions Examples  NZ at TN Mram 4e317154b103 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZColC.lean#L145-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZColC.lean#L145-L147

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
variable {R : Ranks} {Tau : Type} [Fintype Tau] (hc : Tau → HCParam R) (K : ClsPkg)
variable (T : ℕ) [hT : Fact T.Prime]
variable (Dst : ℝ) (hD : 0 < Dst) (du : ℕ) (hdu : 0 < du) (Gam : ℝ) (hG : 1 < Gam)

theorem P2M_Formalism_BasicNotions_Examples__NZ_atTN_Mram_4e317154b103 (hT2 : T ≠ 2) : (atTN hc K T Dst hD du hdu Gam hG).Mram = ⊤ := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«atTN_Mram» := P2M_Formalism_BasicNotions_Examples__NZ_atTN_Mram_4e317154b103
