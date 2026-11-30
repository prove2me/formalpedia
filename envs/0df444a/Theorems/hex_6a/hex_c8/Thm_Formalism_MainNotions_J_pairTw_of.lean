-- Prove2me | Theorems.hex_6a.hex_c8.Thm_Formalism_MainNotions_J_pairTw_of
-- name    : Formalism.MainNotions.J.pairTw_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:09:51.122168+00:00
-- url     : https://prove2.me/theorems/6ac8b27f-90f0-5cfa-ad44-24b642e4798e
-- title:
--   J: pair Tw of
-- statement:
--   The J construction uses the pair Tw of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/DIVfromGLj.lean#L99-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/DIVfromGLj.lean#L99-L125

import Definitions.hex_97.hex_a2.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLi
import Definitions.hex_62.hex_b2.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.WeilJacquetShalikaLaw
variable {D : D7} {L : SizeData₂ D}

theorem Formalism.MainNotions.J.pairTw_of {Dx : DivX D} {T : TwForms D} (hD : DGamDef D) (h6 : PtTw D T) (hp : PerTw D Dx T) (u : D.what₂.Word)
    (μ : D.what₂.Tup) (hμ : μ ≠ D.what₂.mu0) (w : D.what₂.places.Pl) (hQ : D.what₂.places.resChar w ∉ Dx.Qp μ) :
    ∀ z ∈ locW D.what₂.places w ((T.fm u μ).lat D.R.m).L,
    ∀ F ∈ (D.what₂.Mtilde μ).carrier, F ∈ D.what₂.V0 μ →
      ∃ y : D.what₂.LL, D.what₂.embLL y = (D.PTw u μ).Ptil ((T.fm u μ).emb D.R.m z) ((D.eMtTw u μ).symm F) ∧
        (y = 0 ∨ -ur D w (vDG D u w) ≤ (vAdd (D.plEq w) y : ℝ)) := by sorry
