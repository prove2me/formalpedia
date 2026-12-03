-- Prove2me | Theorems.hex_6f.hex_05.Thm_P2M_Formalism_BasicNotions_SizeData__EDef_zeroAbove_024239778cb9
-- name    : P2M_Formalism_BasicNotions_SizeData__EDef_zeroAbove_024239778cb9
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T03:51:00.513108+00:00
-- url     : https://prove2.me/theorems/6f0541c6-bb7f-514b-987c-db321a937426
-- title:
--   P2 M Formalism Basic Notions Size Data  EDef zero Above 024239778cb9: P2 M Formalism Basic Notions Size Data  EDef zero Above 024239778cb9
-- statement:
--   The P2 M Formalism Basic Notions Size Data  EDef zero Above 024239778cb9 construction uses the P2 M Formalism Basic Notions Size Data  EDef zero Above 024239778cb9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/DataErr.lean#L199-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/DataErr.lean#L199-L205

import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_d2.hex_71.Def_Formalism_LocalRingCardinality_DataLatDefs
import Definitions.hex_e4.hex_cb.Def_Formalism_LocalRingCardinality_DataForced
import Definitions.hex_5b.hex_8a.Def_Formalism_LocalRingCardinality_DataLevelD
import Definitions.hex_7a.hex_4a.Def_Formalism_LocalRingCardinality_DataErr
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
open Formalism.FrobeniusOrbits Formalism.MainNotions.G NumberField IsDedekindDomain
open scoped BigOperators

theorem P2M_Formalism_BasicNotions_SizeData__EDef_zeroAbove_024239778cb9 {D : D7} {L : SizeData₂ D} {X : ErrX D} {K : Consts} {c : ErrC} (h : L.EDef X K c)
    (u : D.what₂.Word) (j : ℕ) (hj : j ∈ SizeData₂.lifts D) (w : D.what₂.places.Pl)
    (hX : L.sc.X'' D.R.n < (D.what₂.places.resChar w : ℝ)) (hT : D.what₂.places.resChar w ≠ (D.mem u).A.T)
    (hg : D.what₂.places.resChar w ∉ ({D.host.g 0, D.host.g 1} : Finset ℕ))
    (hd : D.what₂.places.resChar w ≠ D.host.d) (hG : ¬ D.what₂.places.resChar w ∣ (D.mem u).C.DGam) :
    L.E u j w = 0 := by sorry

alias «Formalism».«BasicNotions».«SizeData₂».«EDef».«zeroAbove» := P2M_Formalism_BasicNotions_SizeData__EDef_zeroAbove_024239778cb9
