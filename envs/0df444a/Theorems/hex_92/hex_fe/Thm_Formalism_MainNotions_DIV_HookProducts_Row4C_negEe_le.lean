-- Prove2me | Theorems.hex_92.hex_fe.Thm_Formalism_MainNotions_DIV_HookProducts_Row4C_negEe_le
-- name    : Formalism.MainNotions.DIV.HookProducts.Row4C.negEe_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:19:14.917122+00:00
-- url     : https://prove2.me/theorems/92fe93bc-540c-5519-9e9c-051bdb2017c4
-- title:
--   Row4 C: neg Ee le
-- statement:
--   The Row4 C construction uses the neg Ee le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/HookProducts/GaugeFormBoundOfUniformSize.lean#L12-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/HookProducts/GaugeFormBoundOfUniformSize.lean#L12-L37

import Definitions.hex_38.hex_bf.Def_Formalism_SharpRestriction_Divisibility_HookProducts_LwPNonneg
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_79.hex_ba.Def_Formalism_SharpRestriction_Divisibility_HookProducts_GaugeFormBoundOfUniformSize
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.HookProducts Formalism.MainNotions.DIV.HookProducts.Row4C
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Proofs.HHParts
variable {D : D7} {L : SizeData₂ D}

theorem Formalism.MainNotions.DIV.HookProducts.Row4C.negEe_le (C : ℝ) (h2 : Formalism.MainNotions.LocalQuadraticParts.adm11 D L C) (u : D.what₂.Word) :
    -(L.Ee u) ≤ C * D.R.m * L.B0 := by sorry
