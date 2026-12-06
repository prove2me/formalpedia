-- Prove2me | Theorems.hex_7d.hex_43.Thm_GlobalTheory_SqCls_finite_units_quot_sq_field
-- name    : GlobalTheory.SqCls.finite_units_quot_sq_field
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:16:38.145374+00:00
-- url     : https://prove2.me/theorems/7d432215-6022-5e39-9efe-b354cf585401
-- title:
--   Sq Cls: finite units quot sq field
-- statement:
--   The Sq Cls construction uses the finite units quot sq field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FiniteUnitaryTorusNormClassesAtAllPlaces.lean#L14-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FiniteUnitaryTorusNormClassesAtAllPlaces.lean#L14-L97

import Mathlib
import Definitions.hex_d7.hex_53.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHasCls
import Definitions.hex_4f.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsMulCommutativeCentRealUJ
import Definitions.hex_56.hex_03.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsInfiniteDecomp
import Definitions.hex_91.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteUnitaryTorusNormClassesAtAllPlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.TrEll
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapH diagH)
open scoped TensorProduct ComplexConjugate Matrix Topology
noncomputable section
open GlobalTheory GlobalTheory.SqCls

theorem GlobalTheory.SqCls.finite_units_quot_sq_field {k : Type} [NontriviallyNormedField k] [CompleteSpace k] [ProperSpace k]
    (h2 : (2 : k) ≠ 0) (K : Type) [Field K] [Algebra k K] [FiniteDimensional k K] :
    Finite (Kˣ ⧸ (powMonoidHom 2 : Kˣ →* Kˣ).range) := by sorry
