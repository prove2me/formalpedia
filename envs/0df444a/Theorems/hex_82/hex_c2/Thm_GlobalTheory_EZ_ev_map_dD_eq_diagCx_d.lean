-- Prove2me | Theorems.hex_82.hex_c2.Thm_GlobalTheory_EZ_ev_map_dD_eq_diagCx_d
-- name    : GlobalTheory.EZ.ev_map_dD_eq_diagCx_d
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:24:39.756917+00:00
-- url     : https://prove2.me/theorems/82c2bb77-05e5-5102-b603-a0a3de8a371c
-- title:
--   EZ: ev map d D eq diag Cx d
-- statement:
--   The EZ construction uses the ev map d D eq diag Cx d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HomogeneousClassSubstitution.lean#L19-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HomogeneousClassSubstitution.lean#L19-L26

import Mathlib
import Definitions.hex_13.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasTotalBiChains
import Definitions.hex_d1.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomogeneousClassSubstitution
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits Opposite AlgebraicTopology GlobalTheory.EZ
universe u v
open GlobalTheory GlobalTheory.EZ

theorem GlobalTheory.EZ.ev_map_dD_eq_diagCx_d {C : Type u} [Category.{v} C] [Preadditive C]
    (Y : SimplicialObject (SimplicialObject C)) (n : ℕ) :
    (ev Y).map (dD (n + 1) n) = (diagCx Y).d (n + 1) n := by sorry
