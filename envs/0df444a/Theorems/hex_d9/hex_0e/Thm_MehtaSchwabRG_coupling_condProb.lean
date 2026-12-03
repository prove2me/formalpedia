-- Prove2me | Theorems.hex_d9.hex_0e.Thm_MehtaSchwabRG_coupling_condProb
-- name    : MehtaSchwabRG.coupling_condProb
-- status  : Proved
-- author  : @LG
-- created : 2026-12-02T21:41:47.503745+00:00
-- url     : https://prove2.me/theorems/d90efb5d-2f36-5719-971a-623c0d62b155
-- title:
--   Eq. 22 — the coupling operator is the RBM conditional probability up to the visible factor
-- statement:
--   The coupling operator satisfies $e^{T(v,h)}=p(h\mid v)\,e^{H(v)-H^{RBM}(v)}$ (Eq. 22 of Mehta–Schwab), giving the variational RG operator a probabilistic interpretation as the RBM conditional distribution of hidden given visible spins.
-- source:
--   Mehta & Schwab, An exact mapping between the Variational Renormalization Group and Deep Learning, arXiv:1410.3831 (2014), https://arxiv.org/abs/1410.3831, Eq. 22

import Mathlib
import Definitions.hex_10.hex_bf.Def_MehtaSchwabRG_Defs
open MehtaSchwabRG Real

namespace MehtaSchwabRG
variable {V Hid : Type*} [Fintype V] [Nonempty V] [Fintype Hid] [Nonempty Hid]
theorem coupling_condProb (H : V → ℝ) (E : V → Hid → ℝ) (v : V) (h : Hid) :
    exp (couplingT H E v h) = condProb E v h * exp (H v - hamiltonianRBMVisible E v) := by sorry
end MehtaSchwabRG
