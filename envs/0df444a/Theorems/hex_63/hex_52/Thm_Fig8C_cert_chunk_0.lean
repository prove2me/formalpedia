-- Prove2me | Theorems.hex_63.hex_52.Thm_Fig8C_cert_chunk_0
-- name    : Fig8C.cert_chunk_0
-- status  : Proved
-- author  : @xuanji
-- created : 2026-12-12T15:18:29.934816+00:00
-- url     : https://prove2.me/theorems/63522569-b211-5e4c-82ef-4792c3156cbd
-- title:
--   Figure-eight certificate: secant block 0
-- statement:
--   Let $X_{0}$, $N_{0}$ be the state box and secant matrix of the figure-eight shooting certificate after $0$ integration steps (defined in `Fig8Shooting_Data`, with $X_0$, $N_0$ the initial parameter box and identity secant from `Fig8Shooting_Checker`). Running the verified interval integrator `runS` for 40 further steps of length $h = \tau_0/400$, $\tau_0 = 6.32591398/12$, from $(X_{0}, N_{0})$, with the lobe check `chkNear` on every a-priori box, succeeds and returns exactly $(X_{1}, N_{1})$:
--   $$\mathrm{runS}(X_{0}, N_{0}; 40) = \mathrm{some}\,(X_{1}, N_{1}).$$
--   This is one of ten blocks that together enclose, for every shooting parameter in the initial box, the solution of the three-body problem on $[0,\tau_0]$ together with its parameter derivative; the identity is a finite integer computation, proved by kernel evaluation.
-- source:
--   Kernel-checked step of the computer-assisted existence proof of the figure-eight (Chenciner--Montgomery, Annals of Math. 152 (2000) 881-901, https://arxiv.org/abs/math/0011268); certificate method after Kapela--Zgliczyński, Nonlinearity 16 (2003) 1899-1918

import Definitions.hex_7e.hex_89.Def_Fig8Shooting_Data

open Fig8C

theorem Fig8C.cert_chunk_0 : runS hd h2I chkNear 40 X0 N0 = some (X1, N1) := by sorry
