-- Prove2me | Theorems.hex_bc.hex_14.Thm_GlobalTheory_CompanionTheory_ChartLocBc_tens_of_ring
-- name    : GlobalTheory.CompanionTheory.ChartLocBc.tens_of_ring
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T20:41:10.11652+00:00
-- url     : https://prove2.me/theorems/bc145186-1ca7-55d4-907f-086b8826b426
-- title:
--   Chart Loc Bc: tens of ring
-- statement:
--   The Chart Loc Bc construction uses the tens of ring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/StdSomeZero.lean#L21-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/StdSomeZero.lean#L21-L40

import Mathlib
import Definitions.hex_c7.hex_0f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_PeriodBaseChange_OB
import Definitions.hex_a1.hex_9f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_PolynomialSiteTraces_AdmissibleMap
import Definitions.hex_c1.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ToH0BijectiveOfInitial
import Definitions.hex_57.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartIsGood
import Definitions.hex_39.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartBcOfNe
import Definitions.hex_f3.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmorFrFrame
import Definitions.hex_79.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlatOfEtalePoly
import Definitions.hex_9d.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DividedPowerEnvelopeUniversal
import Definitions.hex_db.hex_66.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DividedPowerEnvelopeExpansion
import Definitions.hex_30.hex_62.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TruncatedEnvelopeFiltrationQuotient
import Definitions.hex_e3.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StdSomeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ChartLocBc

theorem GlobalTheory.CompanionTheory.ChartLocBc.tens_of_ring {R R' : Type} [CommRing R] [CommRing R'] (A₁ A₂ : Algebra R R') (hA : A₁ = A₂)
    {M M' : Type} [AddCommGroup M] [Module R M] [AddCommGroup M'] {B B' : Type} [CommRing B] [CommRing B']
    [Algebra R B] (u : B ≃ₗ[R] M) (v : B' ≃+ M') (i : R' →+* B') (φ : B →+* B')
    (t : letI := A₁; R' ⊗[R] B ≃+* B') (h1 : letI := A₁; ∀ r, t (r ⊗ₜ 1) = i r)
    (h2 : letI := A₁; ∀ x, t (1 ⊗ₜ x) = φ x) (f : Unit → R' → M → M')
    (hf : ∀ n y, f () n (u y) = v (i n * φ y)) :
    letI := A₂; Tens R (N := fun _ : Unit => R') (M := fun _ => M) (M' := M') f := by sorry
