-- Prove2me | Theorems.hex_88.hex_a3.Thm_WeilConjectures_Homological_rightDerivedSingleHomologyNatIso_succ_heq
-- name    : WeilConjectures.Homological.rightDerivedSingleHomologyNatIso_succ_heq
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T07:54:17.689156+00:00
-- url     : https://prove2.me/theorems/88a3f757-845a-51b9-903b-6004773dfb3d
-- title:
--   Recursive description of the reading of a right derived functor
-- statement:
--   For an additive $P$, the reading in degrees $(i+1,q)$ is the inverse of the one-step identification in degrees $(i,i+q)$ followed by the reading in degrees $(i,q)$ (heterogeneous equality).
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (1.5), pp. 21–22 ($\Delta$-functors, their composition and morphisms). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_35.hex_c8.Def_WeilConjectures_PoincareDuality_TraceFKDerivedSingleNat

open WeilConjectures
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits

open WeilConjectures.PoincareDuality.TraceFK (rightDerivedSingleHomologyNatIso)
open private WeilConjectures.PoincareDuality.TraceFK.rightDerivedSingleShiftNat from Definitions.hex_35.hex_c8.Def_WeilConjectures_PoincareDuality_TraceFKDerivedSingleNat
local notation "sN" => WeilConjectures.PoincareDuality.TraceFK.rightDerivedSingleShiftNat
variable {A C : Type*} [Category* A] [Category* C] [Abelian A] [Abelian C]
  [HasDerivedCategory A] [HasDerivedCategory C] [EnoughInjectives A] (P : A ⥤ C) [P.Additive]

theorem WeilConjectures.Homological.rightDerivedSingleHomologyNatIso_succ_heq (i q : ℕ) :
    HEq (rightDerivedSingleHomologyNatIso P (i + 1) q)
      ((sN P (i : ℤ) ((i : ℤ) + (q : ℤ))).symm ≪≫ rightDerivedSingleHomologyNatIso P i q) := by sorry
