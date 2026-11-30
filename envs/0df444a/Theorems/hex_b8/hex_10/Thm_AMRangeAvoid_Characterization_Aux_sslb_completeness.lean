-- Prove2me | Theorems.hex_b8.hex_10.Thm_AMRangeAvoid_Characterization_Aux_sslb_completeness
-- name    : AMRangeAvoid.Characterization.Aux.sslb_completeness
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T07:14:49.646054+00:00
-- url     : https://prove2.me/theorems/b8107844-a2e1-4f8b-84e1-3c72a5add9fa
-- title:
--   Perfect completeness of the SSLB verifier of Theorem 3.3
-- statement:
--   Let $x$ encode a YES instance of Structured Set Lower Bound: a positive threshold $\tau$, a membership circuit $P$ defining $S=\{s\in\{0,1\}^n:\exists w\,P(s,w)=1\}$ and a structure circuit $C$, with $|S|\ge 4\tau$. Then for **every** challenge string $r$ of the prescribed length there is a response $w$ of the prescribed length such that the shifted-hash verifier $V_{\mathrm{SSLB}}$ of Theorem 3.3 accepts $(x,r,w)$:
--
--   $$\forall r\in\{0,1\}^{R(|x|)}\ \exists w\in\{0,1\}^{W(|x|)}:\ V_{\mathrm{SSLB}}(x,r,w)=1.$$
--
--   In the source, the set $G$ of answerable Goldwasser–Sipser challenges has density at least $1/2$ in the YES case (by pairwise independence and Chebyshev's inequality), so a union bound gives $\ell=R+1$ shifts $\Delta_1,\dots,\Delta_\ell$ with $\bigcup_j(G\oplus\Delta_j)=\{0,1\}^R$; Merlin sends these shifts and answers every challenge block.
--
--   **Formalization Note** The prescribed lengths are $R(L)=W(L)=4\cdot10^6(L+1)^{12}$; bits beyond the protocol's raw message lengths are ignored by the verifier.
-- source:
--   Zeyong Li, Derandomizing (Fragments of) Arthur–Merlin with Range Avoidance, STOC 2027 submission #502, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/502.pdf, Theorem 3.3, Completeness, printed pp.15–16 (PDF pp.17–18)

import Definitions.hex_e9.hex_d8.Def_AMRangeAvoid_Characterization_Protocol

namespace AMRangeAvoid.Characterization.Aux

theorem sslb_completeness : ∀ x ∈ SSLB.yes,
    ∀ r : Word (sslbVerifier.random.value x.length),
      ∃ w : Word (sslbVerifier.response.value x.length),
        sslbVerifier.run x (wordBits r) (wordBits w) = true := by sorry

end AMRangeAvoid.Characterization.Aux
