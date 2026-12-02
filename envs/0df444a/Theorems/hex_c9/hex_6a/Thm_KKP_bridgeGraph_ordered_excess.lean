-- Prove2me | Theorems.hex_c9.hex_6a.Thm_KKP_bridgeGraph_ordered_excess
-- name    : KKP.bridgeGraph_ordered_excess
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T11:58:32.149375+00:00
-- url     : https://prove2.me/theorems/c96aae05-4f4a-5343-a8ad-d00270a90815
-- title:
--   KKP: bridge Graph ordered excess
-- statement:
--   The counterexample in the literal ordered-eigenvalue convention of KKP.
--
--   Source: https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/KKP/SpectralWitness.lean#L192-L196
-- source:
--   https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/KKP/SpectralWitness.lean#L192-L196

module
public import Definitions.hex_66.hex_84.Def_KKP_Witness
public import Definitions.hex_32.hex_c1.Def_KKP_Compression
public import Definitions.hex_ce.hex_53.Def_KKP_Certificate
public import Definitions.hex_1e.hex_bd.Def_KKP_SpectralWitness
set_option autoImplicit true
@[expose] public section
public section
open KKP
open Matrix

theorem KKP.bridgeGraph_ordered_excess (s : ℕ) (hs : 3 ≤ s) :
    (4 / 3 : ℝ) * ((bridgeGraph s).edgeFinset.card : ℝ) <
      BN.lambda1 (bridgeGraph s) ^ 2 + BN.lambda2 (bridgeGraph s) ^ 2 := by sorry
