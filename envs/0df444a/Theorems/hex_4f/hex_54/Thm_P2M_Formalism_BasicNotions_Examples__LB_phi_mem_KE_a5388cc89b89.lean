-- Prove2me | Theorems.hex_4f.hex_54.Thm_P2M_Formalism_BasicNotions_Examples__LB_phi_mem_KE_a5388cc89b89
-- name    : P2M_Formalism_BasicNotions_Examples__LB_phi_mem_KE_a5388cc89b89
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T16:38:24.88586+00:00
-- url     : https://prove2.me/theorems/4f542bbb-c4a6-5dae-aa72-09bddf7a0810
-- title:
--   P2 M Formalism Basic Notions Examples  LB phi mem KE a5388cc89b89: P2 M Formalism Basic Notions Examples  LB phi mem KE a5388cc89b89
-- statement:
--   The P2 M Formalism Basic Notions Examples  LB phi mem KE a5388cc89b89 construction uses the P2 M Formalism Basic Notions Examples  LB phi mem KE a5388cc89b89 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NDLocG.lean#L40-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NDLocG.lean#L40-L40

import Definitions.hex_76.hex_e9.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NDLocF
import Definitions.hex_3e.hex_6e.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NDLocG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.LB
open NumberField IsDedekindDomain Polynomial IsLocalRing Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {l : ℕ} [hl : Fact l.Prime]
variable {F : Type} [Field F] [NumberField F]

theorem P2M_Formalism_BasicNotions_Examples__LB_phi_mem_KE_a5388cc89b89 (φ : F →+* PadicAlgCl l) (x : F) : φ x ∈ KE l F := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«LB».«phi_mem_KE» := P2M_Formalism_BasicNotions_Examples__LB_phi_mem_KE_a5388cc89b89
