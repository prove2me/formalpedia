-- Prove2me | Theorems.hex_60.hex_4e.Thm_MehtaSchwabRG_mapping_RG_RBM
-- name    : MehtaSchwabRG.mapping_RG_RBM
-- status  : Proved
-- author  : @LG
-- created : 2026-12-02T21:37:26.067714+00:00
-- url     : https://prove2.me/theorems/604e6dcc-f193-5517-bdf2-05f6da351c0c
-- title:
--   Eq. 21 — the RG coarse-grained Hamiltonian equals the RBM hidden Hamiltonian
-- statement:
--   Under the identification $T(v,h)=-E(v,h)+H(v)$, the coarse-grained RG Hamiltonian equals the RBM hidden-unit Hamiltonian: $H^{RG}(h)=H^{RBM}(h)$ for every hidden configuration $h$ (Eq. 21 of Mehta–Schwab). This is the paper's central exact mapping.
-- source:
--   Mehta & Schwab, An exact mapping between the Variational Renormalization Group and Deep Learning, arXiv:1410.3831 (2014), https://arxiv.org/abs/1410.3831, Eq. 21

import Mathlib
import Definitions.hex_10.hex_bf.Def_MehtaSchwabRG_Defs
open MehtaSchwabRG

namespace MehtaSchwabRG
variable {V Hid : Type*} [Fintype V] [Nonempty V] [Fintype Hid] [Nonempty Hid]
theorem mapping_RG_RBM (H : V → ℝ) (E : V → Hid → ℝ) (h : Hid) :
    hamiltonianRG H E h = hamiltonianRBMHidden E h := by sorry
end MehtaSchwabRG
