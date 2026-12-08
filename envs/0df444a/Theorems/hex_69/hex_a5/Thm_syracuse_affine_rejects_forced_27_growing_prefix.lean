-- Prove2me | Theorems.hex_69.hex_a5.Thm_syracuse_affine_rejects_forced_27_growing_prefix
-- name    : syracuse_affine_rejects_forced_27_growing_prefix
-- status  : Proved
-- author  : @studer
-- created : 2026-12-08T19:27:27.508844+00:00
-- url     : https://prove2.me/theorems/69a5da8e-25ae-580d-a184-c1375d73c9a2
-- title:
--   Uniform Syracuse affine rejection along the forced growing 27 modulo 32 prefix
-- statement:
--   Let $K\ge5$ and let $r$ satisfy $2^K\mid9r+13$. The uniform Syracuse affine search with bit precision $K$ rejects $r$. The congruence forces $r\equiv27\pmod{32}$. This is a statement about the finite certificate at precision $K$.
-- source:
--   The forced prefix used by the verified 27 modulo 32 clock obstruction https://prove2.me/theorems/0981730c-f9ed-5fdd-92dd-1c33acfcccbb, applied to the uniform Syracuse affine certificate https://prove2.me/theorems/b6ea9fb5-c170-58f9-acb1-f81657db7bf5.

import Definitions.hex_b6.hex_ea.Def_syracuseAffineCertificate
import Definitions.hex_2d.hex_5f.Def_syracuseStep

theorem syracuse_affine_rejects_forced_27_growing_prefix (K r : ℕ) (hK : 5≤K) (h : 2^K∣9*r+13) :
    syracuseAffineCertificate K r=false := by sorry
