-- Prove2me | Theorems.hex_67.hex_e9.Thm_KKP_bridgeGraph_spectral_excess
-- name    : KKP.bridgeGraph_spectral_excess
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T11:59:28.92577+00:00
-- url     : https://prove2.me/theorems/67e970a4-01c4-5b28-99e8-22c5a28b7ba5
-- title:
--   KKP: bridge Graph spectral excess
-- statement:
--   The actual graph violates the exact `4m/3` inequality.
--
--   Source: https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/KKP/SpectralWitness.lean#L171-L180
-- source:
--   https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/KKP/SpectralWitness.lean#L171-L180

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

theorem KKP.bridgeGraph_spectral_excess (s : ℕ) (hs : 3 ≤ s) :
    (4 / 3 : ℝ) * ((bridgeGraph s).edgeFinset.card : ℝ) <
      BN.F ((bridgeGraph s).isHermitian_adjMatrix ℝ) := by sorry
