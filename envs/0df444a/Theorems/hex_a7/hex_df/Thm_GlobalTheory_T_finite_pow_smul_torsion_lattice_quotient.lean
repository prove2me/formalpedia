-- Prove2me | Theorems.hex_a7.hex_df.Thm_GlobalTheory_T_finite_pow_smul_torsion_lattice_quotient
-- name    : GlobalTheory.T.finite_pow_smul_torsion_lattice_quotient
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T21:55:06.389221+00:00
-- url     : https://prove2.me/theorems/a7df4e48-264b-4c86-8579-10f5d252d8bc
-- title:
--   T: finite pow smul torsion lattice quotient
-- statement:
--   The T construction uses the finite pow smul torsion lattice quotient property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FinitePowSmulTorsionLatticeQuotientStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FinitePowSmulTorsionLatticeQuotientStatement.lean#L10-L11

import Mathlib
import Definitions.hex_57.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinitePowSmulTorsionLatticeQuotient
import Mathlib
import Definitions.hex_09.hex_e1.Def_Formalism_WachLatticeTwists_LatticeDualFibres_FibreDualStable
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_30.hex_86.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FactorMemCocyclesPowQuot
import Definitions.hex_e0.hex_51.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinitePowSmulTorsionLatticeQuotientStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.RepresentationBoundsCohomology.LOC ReciprocityTheory.Gal GlobalTheory.LocDualInt
open Formalism.NG (KO)
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.finite_pow_smul_torsion_lattice_quotient : ∀ {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [TopologicalSpace O] {V : Type} [AddCommGroup V] [Module O V] [Module (FractionRing O) V] [IsScalarTower O (FractionRing O) V] (T : Submodule O V), IsTopologicalRing O → CompactSpace O → IsAdic (IsLocalRing.maximalIdeal O) → IsLatticeIn T → ∀ ϖ : O, Irreducible ϖ → ∀ n : ℕ, Finite ↥(LinearMap.ker (LinearMap.lsmul O (V ⧸ T) (ϖ ^ n))) := by sorry
