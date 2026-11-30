-- Prove2me | Theorems.hex_b2.hex_05.Thm_AMRangeAvoid_Characterization_Aux_decodeSSLB_code
-- name    : AMRangeAvoid.Characterization.Aux.decodeSSLB_code
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T07:14:29.202994+00:00
-- url     : https://prove2.me/theorems/b2052a55-2497-4ef8-917f-0316b8121e16
-- title:
--   SSLB descriptions decode correctly
-- statement:
--   Every valid Structured Set Lower Bound instance $I=(n,m,\tau,P,C)$ (positive threshold $\tau$, membership circuit $P$ with $n+m$ inputs and one output, structure circuit $C$ with $\lceil\log_2\tau\rceil$ inputs and $n$ outputs, both circuits well formed) is recovered from its binary description:
--
--   $$\mathrm{decode}(\mathrm{code}(I))=I.$$
--
--   This is the round-trip property a reduction to SSLB needs in order to know which instance it has produced.
--
--   **Formalization Note** The description concatenates canonical binary codes of $n$, $m$, $\tau$ and the codes of the two circuits.
-- source:
--   Zeyong Li, Derandomizing (Fragments of) Arthur–Merlin with Range Avoidance, STOC 2027 submission #502, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/502.pdf, Definition 3.1, printed p.14 (PDF p.16): explicit descriptions of SSLB instances

import Definitions.hex_e9.hex_d8.Def_AMRangeAvoid_Characterization_Protocol

namespace AMRangeAvoid.Characterization.Aux

theorem decodeSSLB_code (I : SSLBInstance) (h : I.valid = true) :
    decodeSSLB I.code = some I := by sorry

end AMRangeAvoid.Characterization.Aux
