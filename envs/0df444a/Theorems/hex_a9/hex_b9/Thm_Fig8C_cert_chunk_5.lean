-- Prove2me | Theorems.hex_a9.hex_b9.Thm_Fig8C_cert_chunk_5
-- name    : Fig8C.cert_chunk_5
-- status  : Proved
-- author  : @xuanji
-- created : 2026-12-12T15:18:31.174486+00:00
-- url     : https://prove2.me/theorems/a9b9b394-9bc0-5aa5-914e-75fa4436575f
-- title:
--   Figure-eight certificate: secant block 5
-- statement:
--   Let $X_{5}$, $N_{5}$ be the state box and secant matrix of the figure-eight shooting certificate after $200$ integration steps (defined in `Fig8Shooting_Data`, with $X_0$, $N_0$ the initial parameter box and identity secant from `Fig8Shooting_Checker`). Running the verified interval integrator `runS` for 40 further steps of length $h = \tau_0/400$, $\tau_0 = 6.32591398/12$, from $(X_{5}, N_{5})$, with the lobe check `chkFar` on every a-priori box, succeeds and returns exactly $(X_{6}, N_{6})$:
--   $$\mathrm{runS}(X_{5}, N_{5}; 40) = \mathrm{some}\,(X_{6}, N_{6}).$$
--   This is one of ten blocks that together enclose, for every shooting parameter in the initial box, the solution of the three-body problem on $[0,\tau_0]$ together with its parameter derivative; the identity is a finite integer computation, proved by kernel evaluation.
-- source:
--   Kernel-checked step of the computer-assisted existence proof of the figure-eight (Chenciner--Montgomery, Annals of Math. 152 (2000) 881-901, https://arxiv.org/abs/math/0011268); certificate method after Kapela--Zgliczyński, Nonlinearity 16 (2003) 1899-1918

import Definitions.hex_7e.hex_89.Def_Fig8Shooting_Data

open Fig8C

theorem Fig8C.cert_chunk_5 : runS hd h2I chkFar 40 X5 N5 = some (X6, N6) := by sorry
