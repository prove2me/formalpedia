-- Prove2me | Theorems.hex_76.hex_10.Thm_GlobalTheory_length_H1fT_modPow_le
-- name    : GlobalTheory.length_H1fT_modPow_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:13:50.022602+00:00
-- url     : https://prove2.me/theorems/7610bfc8-75e5-4135-b1e7-131220dcf620
-- title:
--   Global Theory: length H1f T mod Pow le
-- statement:
--   The Global Theory construction uses the length H1f T mod Pow le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PeriodDataCrystallineAdmissible.lean#L11-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PeriodDataCrystallineAdmissible.lean#L11-L51

import Mathlib
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_56.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LengthIntegralCocyclesRationalCoboundariesLeStatement
import Definitions.hex_29.hex_25.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LengthQuotientSmulSupLeIntermediateStatement
import Definitions.hex_0e.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LengthQuotientSpanPowLeMulLengthStatement
import Definitions.hex_22.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LengthQuotientSmulLeFinrankOfEmbeddingStatement
import Definitions.hex_ed.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PeriodDataCrystallineAdmissible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Module
open GlobalTheory

theorem GlobalTheory.length_H1fT_modPow_le : ∀ {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K] [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K] {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B] [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR] [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR] (PD : PeriodData G Qp K₀ K B BdR) {LL : Type} [Field LL] [Algebra Qp LL] {O : Type} [CommRing O] [IsDomain O] [IsPrincipalIdealRing O] [Algebra O LL] [IsFractionRing O LL] {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V] [Module O V] [IsScalarTower O LL V] {ρ : Representation LL G V} [TopologicalSpace V] [ContinuousAdd V] [ContinuousConstSMul LL V] (L : Lattice (O := O) ρ), Module.Finite LL (FiniteCohomology PD ρ) → ∀ n : ℕ, Module.length O (↥(latticeFiniteCocycles PD L) ⧸ ((latticeFiniteCocycles PD L).map ((((PD.p : ℕ) : O) ^ n) • (LinearMap.id : (G → V) →ₗ[O] (G → V))) ⊔ latticeCoboundaries L).comap (latticeFiniteCocycles PD L).subtype) ≤ (n : ℕ∞) * (finrank LL (FiniteCohomology PD ρ) : ℕ∞) * lenOl PD (O := O) + Module.length O ↥(Representation.invariants (repD L)) := by sorry
