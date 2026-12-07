-- Prove2me | Theorems.hex_64.hex_7c.Thm_GlobalTheory_TrEllSum_finsum_group
-- name    : GlobalTheory.TrEllSum.finsum_group
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:06:24.89148+00:00
-- url     : https://prove2.me/theorems/647ca302-d24a-5de3-9987-cd1d4d6aa073
-- title:
--   Tr Ell Sum: finsum group
-- statement:
--   The Tr Ell Sum construction uses the finsum group property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/EllipticPart.lean#L31-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/EllipticPart.lean#L31-L45

import Mathlib
import Definitions.hex_d7.hex_53.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHasCls
import Definitions.hex_35.hex_87.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsInertPlOfInertOff
import Definitions.hex_49.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FinitePreimageOfNhdsZero
import Definitions.hex_db.hex_59.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EventuallyUnitaryTorusOrbitalClassTrivialLocalStatement
import Definitions.hex_b1.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocalStableOrbitalIntegralsWellDefinedStatement
import Definitions.hex_75.hex_05.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralCharpolyKernelEqStableOrbitalIntegralsStatement
import Definitions.hex_0f.hex_94.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsTorusClassOfIrreducibleCharpolyUnitaryStatement
import Definitions.hex_16.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryTorusCompactQuotientFiniteVolumeStatement
import Definitions.hex_04.hex_50.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EllipticPart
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
open scoped TensorProduct ComplexConjugate Matrix
noncomputable section
open GlobalTheory GlobalTheory.TrEllSum

theorem GlobalTheory.TrEllSum.finsum_group {G Q I : Type} (c : G → Q) (ι : I → Q) (hι : Function.Injective ι) (p : G → Prop)
    (hp : ∀ g, p g ↔ ∃ i, c g = ι i) {u : G → ℂ} (hu : (Function.support u).Finite) (S : Finset I)
    (hS : ∀ g i, u g ≠ 0 → c g = ι i → i ∈ S) :
    ∑ᶠ δ : {δ // p δ}, u δ.1 = ∑ i ∈ S, ∑ᶠ δ : {δ // c δ = ι i}, u δ.1 := by sorry
