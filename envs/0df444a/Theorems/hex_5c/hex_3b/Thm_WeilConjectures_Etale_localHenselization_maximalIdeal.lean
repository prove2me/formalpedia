-- Prove2me | Theorems.hex_5c.hex_3b.Thm_WeilConjectures_Etale_localHenselization_maximalIdeal
-- name    : WeilConjectures.Etale.localHenselization_maximalIdeal
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T06:57:30.990338+00:00
-- url     : https://prove2.me/theorems/5c3b5fa1-ccd2-5826-a8cd-a864c3936ef2
-- title:
--   The maximal ideal of $R^h$ is $\mathfrak m_RR^h$
-- statement:
--   For a local ring $R$, the maximal ideal of its henselization is $\mathfrak m_RR^h$.
-- source:
--   Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Lemma 46.1 (tag 07QM), p. 113. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_67.hex_11.Def_WeilConjectures_ArtinApprox_AlgPSUnivHeavy2
import Mathlib

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale
set_option autoImplicit false
universe u
open IsLocalRing
open WeilConjectures.Etale.Henselization
variable (R : Type u) [hRingR : CommRing R] [hLocalR : IsLocalRing R]

theorem WeilConjectures.Etale.localHenselization_maximalIdeal :
    maximalIdeal (pairHenselization (maximalIdeal R)) =
      (maximalIdeal R).map (algebraMap R (pairHenselization (maximalIdeal R))) := by sorry
