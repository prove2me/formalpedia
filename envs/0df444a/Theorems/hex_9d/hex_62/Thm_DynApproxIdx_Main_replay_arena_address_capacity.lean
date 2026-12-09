-- Prove2me | Theorems.hex_9d.hex_62.Thm_DynApproxIdx_Main_replay_arena_address_capacity
-- name    : DynApproxIdx.Main.replay_arena_address_capacity
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T13:35:22.871082+00:00
-- url     : https://prove2.me/theorems/9d623ed1-8982-5d20-b00b-3dbc77457144
-- title:
--   Uniform polynomial arena capacity and a signed word margin for replay
-- statement:
--   A simulated fixed-scale index of scale $s\ge2$ has a space envelope $KsW(s)$, where $W(s)=c^k(\log_2 s)^{k+e}/k!$. Suppose a compact arena has at most $H(1+s+KsW(s))$ slots. For a fixed offset $b$ and fixed interleave stride $r$, put $A=b+(r+1)(m+1)$ for an actual footprint $m$ in this envelope. There is a natural exponent $a$, independent of the scale, the history and the error parameter $k$, such that
--   $$ A+1\le s^a,\qquad \lceil\log_2(A+1)\rceil \le a\lceil\log_2s\rceil.$$
--   If $s$ is at most the maximum size of the external stream and the host width is at least $(a+1)$ times its binary-log width unit, then $A<2^{w-1}$. This covers the arena's end pointer, strided node fields, and a signed countdown for clearing storage. The local logarithmic bound also limits the height charged for searching its node slots.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4. Original address-capacity lemma for the deterministic space bound of §3.2 and the word-RAM implementation of periodic rebuilding in Appendix A, lines 2231–2303. The exponential series bounds each scale-work term uniformly in k.

import Definitions.hex_ad.hex_26.Def_DynApproxIdx_Main_ReplayWork

namespace DynApproxIdx.Main

theorem replay_arena_address_capacity (c : ℝ) (e : ℕ) (hc : 1 < c)
    (K H : ℝ) (hK : 0 ≤ K) (hH : 0 ≤ H) (base stride : ℕ) :
    ∃ a : ℕ, ∀ k s m : ℕ, 2 ≤ s →
      (m : ℝ) ≤ H*(1+s+K*s*scaleWork c e k s) →
      let A := base+(stride+1)*(m+1)
      A+1 ≤ s^a ∧ Nat.clog 2 (A+1) ≤ a*Nat.clog 2 s ∧
        ∀ (σ : List Op) (w : ℕ), s ≤ maxLen k σ →
          (a+1)*widthReq k σ ≤ w → A < 2^(w-1) := by sorry

end DynApproxIdx.Main
