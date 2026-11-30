-- Prove2me | Theorems.hex_53.hex_b2.Thm_GlobalTheory_Cyc_UnitGen_of_tie
-- name    : GlobalTheory.Cyc.UnitGen.of_tie
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:42:06.597906+00:00
-- url     : https://prove2.me/theorems/53b2d7db-3fd2-5e66-a743-7bbbc7aca6dc
-- title:
--   Unit Gen: of tie
-- statement:
--   The Unit Gen construction uses the of tie property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ZlWcbInjective.lean#L77-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ZlWcbInjective.lean#L77-L110

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_37.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeNhds
import Definitions.hex_4d.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZlWcbInjective
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation TensorProduct
open GlobalTheory GlobalTheory.Cyc GlobalTheory.Cyc.UnitGen
variable {l : ℕ} [Fact l.Prime]
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}

theorem GlobalTheory.Cyc.UnitGen.of_tie {W : LocWach PD LL O v n} {RA R : Type} [CommRing RA] [CommRing R] [Algebra O RA]
    [Algebra O R] {inclR : RA →ₐ[O] R} {φR : R →ₐ[O] R} {gR : G → (R →ₐ[O] R)} {πA : RA}
    (E : EtTie W RA R inclR φR gR πA) (hO : Function.Injective (algebraMap O LL))
    (hinj : Function.Injective (algebraMap O R))
    (hf : ∀ b, φR b = b → ∃ x : O, b = algebraMap O R x)
    (hT : ∀ b, TWmap φR W.one b = b → ∃ t : ↥W.one.L.T, b = (1 : R) ⊗ₜ[O] t)
    (e : W.DD W.one) (t : ↥W.one.L.T) (hN : W.N W.one = Submodule.span (LetA O n) {e})
    (hφ : W.φD W.one e = e) (ht : Submodule.span O {(t : W.one.V)} = W.one.L.T) :
    ∃ u : Oˣ, E.jD W.one e = algebraMap O R u ⊗ₜ[O] t := by sorry
