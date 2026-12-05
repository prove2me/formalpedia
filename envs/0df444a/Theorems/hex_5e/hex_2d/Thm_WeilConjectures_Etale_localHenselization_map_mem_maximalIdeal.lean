-- Prove2me | Theorems.hex_5e.hex_2d.Thm_WeilConjectures_Etale_localHenselization_map_mem_maximalIdeal
-- name    : WeilConjectures.Etale.localHenselization_map_mem_maximalIdeal
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T06:57:29.708495+00:00
-- url     : https://prove2.me/theorems/5e2dd907-c053-5ed7-a1f0-33d3d767bcc3
-- title:
--   Elements of $\mathfrak m_R$ stay in the maximal ideal of $R^h$
-- statement:
--   For a local ring $R$ and $t\in\mathfrak m_R$, the image of $t$ in $R^h$ lies in its maximal ideal.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_67.hex_11.Def_WeilConjectures_ArtinApprox_AlgPSUnivHeavy2
import Mathlib

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale
set_option autoImplicit false
universe u
open IsLocalRing
open WeilConjectures.Etale.Henselization

theorem WeilConjectures.Etale.localHenselization_map_mem_maximalIdeal
    (R : Type u) [hRingR : CommRing R] [hLocalR : IsLocalRing R]
    (t : R) (ht : t ∈ maximalIdeal R) :
    algebraMap R (pairHenselization (maximalIdeal R)) t ∈
      maximalIdeal (pairHenselization (maximalIdeal R)) := by sorry
