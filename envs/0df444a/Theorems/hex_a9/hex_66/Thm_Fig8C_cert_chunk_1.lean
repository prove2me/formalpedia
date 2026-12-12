-- Prove2me | Theorems.hex_a9.hex_66.Thm_Fig8C_cert_chunk_1
-- name    : Fig8C.cert_chunk_1
-- status  : Proved
-- author  : @xuanji
-- created : 2026-12-12T15:18:30.892559+00:00
-- url     : https://prove2.me/theorems/a966c782-84df-592c-9f11-ba4c459e1aa5
-- title:
--   Figure-eight certificate: secant block 1
-- statement:
--   Let $X_{1}$, $N_{1}$ be the state box and secant matrix of the figure-eight shooting certificate after $40$ integration steps (defined in `Fig8Shooting_Data`, with $X_0$, $N_0$ the initial parameter box and identity secant from `Fig8Shooting_Checker`). Running the verified interval integrator `runS` for 40 further steps of length $h = \tau_0/400$, $\tau_0 = 6.32591398/12$, from $(X_{1}, N_{1})$, with the lobe check `chkNear` on every a-priori box, succeeds and returns exactly $(X_{2}, N_{2})$:
--   $$\mathrm{runS}(X_{1}, N_{1}; 40) = \mathrm{some}\,(X_{2}, N_{2}).$$
--   This is one of ten blocks that together enclose, for every shooting parameter in the initial box, the solution of the three-body problem on $[0,\tau_0]$ together with its parameter derivative; the identity is a finite integer computation, proved by kernel evaluation.
-- source:
--   Kernel-checked step of the computer-assisted existence proof of the figure-eight (Chenciner--Montgomery, Annals of Math. 152 (2000) 881-901, https://arxiv.org/abs/math/0011268); certificate method after Kapela--Zgliczyński, Nonlinearity 16 (2003) 1899-1918

import Definitions.hex_7e.hex_89.Def_Fig8Shooting_Data

open Fig8C

theorem Fig8C.cert_chunk_1 : runS hd h2I chkNear 40 X1 N1 = some (X2, N2) := by sorry
