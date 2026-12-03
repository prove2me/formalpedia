-- Prove2me | Theorems.hex_80.hex_f7.Thm_P2M_Formalism_BasicNotions_Examples__NZ_lbl_nonempty_221556994f38
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_lbl_nonempty_221556994f38
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T09:05:07.483743+00:00
-- url     : https://prove2.me/theorems/80f7cdd1-3abf-514d-8206-7e6a7fccb027
-- title:
--   P2 M Formalism Basic Notions Examples  NZ lbl nonempty 221556994f38: P2 M Formalism Basic Notions Examples  NZ lbl nonempty 221556994f38
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ lbl nonempty 221556994f38 construction uses the P2 M Formalism Basic Notions Examples  NZ lbl nonempty 221556994f38 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZTypeH.lean#L23-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZTypeH.lean#L23-L34

import Definitions.hex_d6.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZTypeF
import Definitions.hex_f8.hex_c8.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZTypeG
import Definitions.hex_06.hex_20.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZTypeH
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
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
attribute [local instance] neZero_g fact_g Classical.propDecidable
variable {R : Ranks} (H : Host R)

theorem P2M_Formalism_BasicNotions_Examples__NZ_lbl_nonempty_221556994f38 (ht : THyp H) (p : ℕ) (hp : p.Prime) (h1 : R.r < 2 * p) (h2 : p + 3 ≤ R.r) :
    Nonempty (Lbl H) := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«lbl_nonempty» := P2M_Formalism_BasicNotions_Examples__NZ_lbl_nonempty_221556994f38
