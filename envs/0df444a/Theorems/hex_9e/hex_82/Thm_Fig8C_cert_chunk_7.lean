-- Prove2me | Theorems.hex_9e.hex_82.Thm_Fig8C_cert_chunk_7
-- name    : Fig8C.cert_chunk_7
-- status  : Proved
-- author  : @xuanji
-- created : 2026-12-12T15:18:30.263488+00:00
-- url     : https://prove2.me/theorems/9e82e55b-e818-5226-bf16-a8b782d70db5
-- title:
--   Figure-eight certificate: secant block 7
-- statement:
--   Let $X_{7}$, $N_{7}$ be the state box and secant matrix of the figure-eight shooting certificate after $280$ integration steps (defined in `Fig8Shooting_Data`, with $X_0$, $N_0$ the initial parameter box and identity secant from `Fig8Shooting_Checker`). Running the verified interval integrator `runS` for 40 further steps of length $h = \tau_0/400$, $\tau_0 = 6.32591398/12$, from $(X_{7}, N_{7})$, with the lobe check `chkFar` on every a-priori box, succeeds and returns exactly $(X_{8}, N_{8})$:
--   $$\mathrm{runS}(X_{7}, N_{7}; 40) = \mathrm{some}\,(X_{8}, N_{8}).$$
--   This is one of ten blocks that together enclose, for every shooting parameter in the initial box, the solution of the three-body problem on $[0,\tau_0]$ together with its parameter derivative; the identity is a finite integer computation, proved by kernel evaluation.
-- source:
--   Kernel-checked step of the computer-assisted existence proof of the figure-eight (Chenciner--Montgomery, Annals of Math. 152 (2000) 881-901, https://arxiv.org/abs/math/0011268); certificate method after Kapela--Zgliczyński, Nonlinearity 16 (2003) 1899-1918

import Definitions.hex_7e.hex_89.Def_Fig8Shooting_Data

open Fig8C

theorem Fig8C.cert_chunk_7 : runS hd h2I chkFar 40 X7 N7 = some (X8, N8) := by sorry
