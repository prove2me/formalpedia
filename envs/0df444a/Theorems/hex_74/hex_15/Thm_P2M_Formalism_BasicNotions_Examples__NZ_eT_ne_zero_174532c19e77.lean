-- Prove2me | Theorems.hex_74.hex_15.Thm_P2M_Formalism_BasicNotions_Examples__NZ_eT_ne_zero_174532c19e77
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_eT_ne_zero_174532c19e77
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T04:04:04.282175+00:00
-- url     : https://prove2.me/theorems/7415a8dd-a50e-5339-8b39-8dcc9595b2e8
-- title:
--   P2 M Formalism Basic Notions Examples  NZ e T ne zero 174532c19e77: P2 M Formalism Basic Notions Examples  NZ e T ne zero 174532c19e77
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ e T ne zero 174532c19e77 construction uses the P2 M Formalism Basic Notions Examples  NZ e T ne zero 174532c19e77 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZTypeF.lean#L106-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZTypeF.lean#L106-L107

import Definitions.hex_d3.hex_20.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZTypeE
import Definitions.hex_0d.hex_3c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZTypeC
import Definitions.hex_d6.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZTypeF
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
open MonoidAlgebra
attribute [local instance] Classical.propDecidable
variable (K : Type) [Field K] (Γ : Type) [Group Γ] [Finite Γ]
variable {K Γ}

theorem P2M_Formalism_BasicNotions_Examples__NZ_eT_ne_zero_174532c19e77 [CharZero K] : eT K Γ ≠ 0 := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«eT_ne_zero» := P2M_Formalism_BasicNotions_Examples__NZ_eT_ne_zero_174532c19e77
