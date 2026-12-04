-- Prove2me | Theorems.hex_c5.hex_ab.Thm_Formalism_MainNotions_DIV_HookProducts_AdmPtTw_S_spanT
-- name    : Formalism.MainNotions.DIV.HookProducts.AdmPtTw.S_spanT
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T19:48:51.878152+00:00
-- url     : https://prove2.me/theorems/c5ab0765-e88d-5d47-8aaa-359aecd1d257
-- title:
--   Adm Pt Tw: S span T
-- statement:
--   The Adm Pt Tw construction uses the S span T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/HookProducts/AdmPtTw.lean#L67-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/HookProducts/AdmPtTw.lean#L67-L70

import Mathlib
import Definitions.hex_17.hex_4c.Def_Formalism_SharpRestriction_Divisibility_WeightDegreeSizes
import Definitions.hex_e8.hex_ba.Def_Formalism_SharpRestriction_GlobalSchurBounds_FiniteModelOfAdmissibleTransports
import Definitions.hex_82.hex_14.Def_Formalism_LocalToGlobal_HilbertRowConditions_RowPin
import Definitions.hex_c1.hex_80.Def_Formalism_SharpRestriction_Divisibility_HookProducts_AdmPtTw
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Ker NumberField
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.HookProducts Formalism.MainNotions.DIV.HookProducts.AdmPtTw
variable {D : D7} {T : TwForms D} {u : D.what₂.Word} {μ : D.what₂.Tup}

theorem Formalism.MainNotions.DIV.HookProducts.AdmPtTw.S_spanT (i : ℕ) (w : D.what₂.places.Pl) :
    Submodule.span D.what₂.LL ((T.fm u μ).S i w : Set ((T.fm u μ).lat i).V) = ⊤ := by sorry
