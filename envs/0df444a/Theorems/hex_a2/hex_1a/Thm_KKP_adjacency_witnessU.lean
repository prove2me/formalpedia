-- Prove2me | Theorems.hex_a2.hex_1a.Thm_KKP_adjacency_witnessU
-- name    : KKP.adjacency_witnessU
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T11:58:55.430057+00:00
-- url     : https://prove2.me/theorems/a21ae906-a2a9-53c1-983d-e75bf4920abe
-- title:
--   KKP: adjacency witness U
-- statement:
--   The adjacency action on the first integer vector.
--
--   Source: https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/KKP/Witness.lean#L33-L49
-- source:
--   https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/KKP/Witness.lean#L33-L49

module
public import Definitions.hex_54.hex_99.Def_KKP_Bridge
public import Definitions.hex_66.hex_84.Def_KKP_Witness
set_option autoImplicit true
@[expose] public section
public section
open KKP
open Matrix

theorem KKP.adjacency_witnessU (s : ℕ) (hs : 0 < s) (v : BridgeVertex s) :
    ((bridgeGraph s).adjMatrix ℝ *ᵥ witnessU s) v =
      match v with
      | .inl _ => 2 * (s : ℝ)
      | .inr b => if b.val = 0 then 1 else 0 := by sorry
