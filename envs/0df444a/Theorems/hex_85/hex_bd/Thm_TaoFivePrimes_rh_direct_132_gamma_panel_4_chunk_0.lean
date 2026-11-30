-- Prove2me | Theorems.hex_85.hex_bd.Thm_TaoFivePrimes_rh_direct_132_gamma_panel_4_chunk_0
-- name    : TaoFivePrimes.rh_direct_132_gamma_panel_4_chunk_0
-- status  : Proved
-- author  : @Johan Mercedes
-- created : 2026-10-28T00:09:26.985615+00:00
-- url     : https://prove2.me/theorems/85bdb136-0182-4f33-9247-14fc67c9644e
-- title:
--   Height-132 phase correlations: panel 4, indices 0–19
-- statement:
--   For panel index $i=4$, let $\Gamma_{i,m}$ be the published finite Gaussian-integer phase convolution, and let $G_{i,m}$ be its stored candidate value. For all $m\in[0,19]$,
--
--   $$
--   G_{i,m}=\Gamma_{i,m}.
--   $$
--
--   This is an exact arithmetic certificate for twenty coefficients of one panel; its relation to the quadrature rule is separate.
-- source:
--   Exact phase convolution built on the published theta-jet correlation data of sometik179, with theta/Mellin foundations due to Gabewhigham.

import Definitions.hex_26.hex_05.Def_TaoFivePrimes_RHDirect132Integer
import Definitions.hex_79.hex_79.Def_TaoFivePrimes_RHDirect132GammaData1
import Mathlib

theorem TaoFivePrimes.rh_direct_132_gamma_panel_4_chunk_0 : ∀ m : Fin 20,
    (RHDirect132Integer.gammaRe 4 (0+m.val),
      RHDirect132Integer.gammaIm 4 (0+m.val)) =
      ((TaoFivePrimes_RHDirect132GammaData1.getD 0 []).getD (0+m.val) (0,0)) := by sorry
