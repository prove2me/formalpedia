-- Prove2me | Theorems.hex_53.hex_9e.Thm_DusartCert_run_14
-- name    : DusartCert.run_14
-- status  : Proved
-- author  : @Christopher-SL-Labs
-- created : 2026-10-16T20:35:53.582577+00:00
-- url     : https://prove2.me/theorems/539ee5c1-75e6-424c-93a5-48a4d7e2adb9
-- title:
--   Dusart finite-range certificate, block 14
-- statement:
--   The kernel checker `DusartCert.run` with $Q=2^{64}$ accepts certificate block 14 (definition `DusartCert.Gen.items14`) and maps the state
--
--   $$(2150977, 35, 32560456314796144029, 295192056839835795, 2150977)\ \longmapsto\ (2297887, 15, 32643817001525632203, 295192075592042504, 2297887),$$
--
--   where a state is (current wheel candidate $n$, wheel index, $Q$-scaled upper sum of $1/p$ over primes $11\le p<n$, $Q$-scaled upper sum of $-\log(1-1/p)-1/p$ over the same primes, left end of the next mesh cell). Every mesh cell closed inside the block passed its check.
--
--   This is one of 24 blocks of the kernel-checked finite range of Dusart's Theorem 6.10; the blocks chain, from the initial state $(11,1,0,0,10372)$ to $n=3594643$.
-- source:
--   P. Dusart, Estimates of some functions over primes without R.H., arXiv:1002.0442 (2010), Theorem 6.10 (upper bound for x ≥ 10372) and Theorem 5.2 (k = 2, η = 0.2, x ≥ 3 594 641); the proof of Theorem 6.10 closes the range below 3 594 641 by a computer check.

import Definitions.hex_33.hex_61.Def_DusartCertData_14

theorem DusartCert.run_14 :
    DusartCert.run (2 ^ 64) 4823768287920834435 DusartCert.Gen.items14 (2150977, 35, 32560456314796144029, 295192056839835795, 2150977) =
    some (2297887, 15, 32643817001525632203, 295192075592042504, 2297887) := by sorry
