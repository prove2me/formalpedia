-- Prove2me | Theorems.hex_53.hex_d1.Thm_P2M_Formalism_BasicNotions_Examples__NZ_det_ind_aaea6a3088d3
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_det_ind_aaea6a3088d3
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T14:57:51.412149+00:00
-- url     : https://prove2.me/theorems/53d1f636-1b97-5bea-876f-529351ee98da
-- title:
--   P2 M Formalism Basic Notions Examples  NZ det ind aaea6a3088d3: P2 M Formalism Basic Notions Examples  NZ det ind aaea6a3088d3
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ det ind aaea6a3088d3 construction uses the P2 M Formalism Basic Notions Examples  NZ det ind aaea6a3088d3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowV.lean#L11-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowV.lean#L11-L58

import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Definitions.hex_56.hex_61.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowV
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
open Formalism.BasicNotions MvPolynomial

theorem P2M_Formalism_BasicNotions_Examples__NZ_det_ind_aaea6a3088d3 {p N : ℕ} (I : Fin p ↪o Fin N) {C : Type} [CommRing C] :
    (Matrix.of fun i k : Fin p => if (i : ℕ) = (I k : ℕ) then (1 : C) else 0).det =
      if ∀ k, (I k : ℕ) = k then 1 else 0 := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«det_ind» := P2M_Formalism_BasicNotions_Examples__NZ_det_ind_aaea6a3088d3
