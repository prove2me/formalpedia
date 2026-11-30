-- Prove2me | Theorems.hex_ca.hex_57.Thm_TaoFivePrimes_rh_direct_132_gamma_panel_2_chunk_2
-- name    : TaoFivePrimes.rh_direct_132_gamma_panel_2_chunk_2
-- status  : Proved
-- author  : @Johan Mercedes
-- created : 2026-10-28T00:09:15.479492+00:00
-- url     : https://prove2.me/theorems/ca57d04b-c0bc-4a55-b957-e27fe01a1033
-- title:
--   Height-132 phase correlations: panel 2, indices 40–59
-- statement:
--   For panel index $i=2$, let $\Gamma_{i,m}$ be the published finite Gaussian-integer phase convolution, and let $G_{i,m}$ be its stored candidate value. For all $m\in[40,59]$,
--
--   $$
--   G_{i,m}=\Gamma_{i,m}.
--   $$
--
--   This is an exact arithmetic certificate for twenty coefficients of one panel; its relation to the quadrature rule is separate.
-- source:
--   Exact phase convolution built on the published theta-jet correlation data of sometik179, with theta/Mellin foundations due to Gabewhigham.

import Definitions.hex_26.hex_05.Def_TaoFivePrimes_RHDirect132Integer
import Definitions.hex_b9.hex_08.Def_TaoFivePrimes_RHDirect132GammaData0
import Mathlib

theorem TaoFivePrimes.rh_direct_132_gamma_panel_2_chunk_2 : ∀ m : Fin 20,
    (RHDirect132Integer.gammaRe 2 (40+m.val),
      RHDirect132Integer.gammaIm 2 (40+m.val)) =
      ((TaoFivePrimes_RHDirect132GammaData0.getD 2 []).getD (40+m.val) (0,0)) := by sorry
