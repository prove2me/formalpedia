-- Prove2me | Theorems.hex_b2.hex_2a.Thm_P2M_Formalism_BasicNotions_Spaces_X__posDef_bdf7ba32758c
-- name    : P2M_Formalism_BasicNotions_Spaces_X__posDef_bdf7ba32758c
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T05:04:24.777125+00:00
-- url     : https://prove2.me/theorems/b22aa91b-acac-4c15-8f90-abdc84de4a78
-- title:
--   P2 M Formalism Basic Notions Spaces X  pos Def bdf7ba32758c: P2 M Formalism Basic Notions Spaces X  pos Def bdf7ba32758c
-- statement:
--   The P2 M Formalism Basic Notions Spaces X  pos Def bdf7ba32758c construction uses the P2 M Formalism Basic Notions Spaces X  pos Def bdf7ba32758c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/PosOfIsomEmb.lean#L130-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/PosOfIsomEmb.lean#L130-L140

import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_c4.hex_da.Def_Formalism_LocalRingCardinality_PosOfIsomEmb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions
open NumberField
variable {R : Ranks} {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E]
  [Algebra F E]

theorem P2M_Formalism_BasicNotions_Spaces_X__posDef_bdf7ba32758c (S : Spaces R F E) (hYm : ∀ τ : E →+* ℂ, (S.Y R.m).sig τ = sigYD R R.m) :
    S.X'.IsPosDef := by sorry

alias «Formalism».«BasicNotions».«Spaces».«X'_posDef» := P2M_Formalism_BasicNotions_Spaces_X__posDef_bdf7ba32758c
