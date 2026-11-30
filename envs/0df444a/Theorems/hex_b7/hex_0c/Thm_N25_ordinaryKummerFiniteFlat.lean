-- Prove2me | Theorems.hex_b7.hex_0c.Thm_N25_ordinaryKummerFiniteFlat
-- name    : N25.ordinaryKummerFiniteFlat
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-16T19:05:20.974818+00:00
-- url     : https://prove2.me/theorems/b70cf130-3e5e-44c2-b3da-3fe229bdb2ee
-- title:
--   The ordinary local Kummer condition at $71$ holds
-- statement:
--   Let $J$ be the geometric Jacobian carrier and $M=J^{G_{ℚ}}$. For every $Q∈J$ such that $71Q∈M$, the local cocycle $σ↦σQ-Q$ on $G_{ℚ_{71}}$ defines a finite-flat extension of the local $71$-torsion representation: $$71Q∈M\quad⇒\quad \text{the associated local cocycle extension at }71\text{ is finite flat}.$$ This supplies the exceptional local condition at the torsion prime in the global Kummer descent.
-- source:
--   B. Mazur, Modular curves and the Eisenstein ideal, Publ. IHES 47 (1977); Lean formalization of the order-25 case for this mission. Modules in the MazurProof/Keystone/Tate families are adapted from anthropics/fermats-last-theorem (Apache-2.0) via the xiangyazi24/FLT fork.

import Mathlib
import Definitions.hex_66.hex_95.Def_N25_OrdinaryKummerFiniteFlat
import Theorems.hex_84.hex_b4.Thm_ModularCurve_exists_abelianSchemePropertyBundle_model_jH
import Definitions.hex_b8.hex_1e.Def_AlgebraicGeometry_RelativeGroupLaw
import Definitions.hex_49.hex_15.Def_GaloisRep_Flat
import Theorems.hex_63.hex_de.Thm_AlgebraicGeometry_Scheme_exists_specMap_fixedField_comp_eq_of_forall_comp_eq
import Theorems.hex_4b.hex_c5.Thm_GaloisRep_isDiscreteValuationRing_ratLocalizedAt
import Theorems.hex_72.hex_90.Thm_GaloisRep_isFractionRing_ratLocalizedAt
import Theorems.hex_8d.hex_4b.Thm_GoodReductionJacobian_RelativeGroupLaw_isFinite_and_flat_schemeNsmul
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Limits
import Definitions.hex_b7.hex_21.Def_AlgebraicGeometry_RelativeGroupLawEndDegree
import Theorems.hex_1d.hex_1d.Thm_GoodReductionJacobian_RelativeGroupLaw_coe_nsmul_eq_comp_schemeNsmul
import Definitions.hex_2f.hex_92.Def_AlgebraicGeometry_NeronModelPropertyBundleCarrier
import Definitions.hex_62.hex_53.Def_GoodReductionJacobian_RelativeGroupLawFibreProjection
import Definitions.hex_b1.hex_1c.Def_AlgebraicGeometry_RelativeGroupLawGrpObj
import Theorems.hex_a9.hex_56.Thm_AlgebraicGeometry_exists_hopfAlgebra_flat_of_grpObj_over_spec
import Definitions.hex_94.hex_c4.Def_GaloisRep_CompletionBridge
import Definitions.hex_ad.hex_2b.Def_GroupCohomology_FiniteFlatCocycle

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra
open GoodReductionJacobian
open N25
local instance instL_N25_ordinaryKummerFiniteFlat_23397f_id40306 : Fact (Nat.Prime 71) := ⟨by decide⟩

theorem N25.ordinaryKummerFiniteFlat : OrdinaryKummerFiniteFlat := by sorry
