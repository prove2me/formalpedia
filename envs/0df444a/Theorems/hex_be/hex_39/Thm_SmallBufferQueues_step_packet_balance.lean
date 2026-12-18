-- Prove2me | Theorems.hex_be.hex_39.Thm_SmallBufferQueues_step_packet_balance
-- name    : SmallBufferQueues.step_packet_balance
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T21:51:47.427639+00:00
-- url     : https://prove2.me/theorems/be39aef4-fa91-50cf-8f1a-c1added4adee
-- title:
--   Exact one-step packet balance including server buffers
-- statement:
--   Let $P$ and $P'$ be the total numbers of packets in queues and buffers before and after a step. Write $A$ for the number of arrivals and $D$ for the number of occupied buffers that are successfully served, counting occupancy after admissions. For every state, choice vector and realization of the noise,
--   $$
--    P'+D=P+A.
--   $$
--
--   Summing the identity over a period accounts for packets already buffered at its start.
-- source:
--   Abel et al., https://arxiv.org/pdf/2502.08898v2, p. 4, model steps 1–3, and p. 6, service accounting in Lemma 2.

import Definitions.hex_69.hex_41.Def_SmallBufferQueues_step

open SmallBufferQueues Classical

theorem SmallBufferQueues.step_packet_balance {n m : ℕ} (S : System n m) (x : State n m) (ξ : Noise n m)
    (a : Fin n → Fin m) :
    (step S x ξ a).packets +
      (∑ j, if (x.buf j = true ∨ ∃ i, accepted S x ξ a i ∧ a i = j) ∧ served S ξ j then 1 else 0)
    = x.packets + (∑ i, if arrives S ξ i then 1 else 0) := by sorry
