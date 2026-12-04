-- Prove2me | Theorems.hex_55.hex_f1.Thm_GlobalTheory_CompanionTheory_AcrUniv_tens_desc
-- name    : GlobalTheory.CompanionTheory.AcrUniv.tens_desc
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T00:47:06.026054+00:00
-- url     : https://prove2.me/theorems/55f1b99c-02c6-5e75-be5d-a09d258ae590
-- title:
--   Acr Univ: tens desc
-- statement:
--   The Acr Univ construction uses the tens desc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PeriodRingUniversalProperty.lean#L52-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PeriodRingUniversalProperty.lean#L52-L78

import Mathlib
import Definitions.hex_32.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_MapUSharp
import Definitions.hex_30.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationOfValuationModSquare
import Definitions.hex_c4.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsAdicCompleteOfPowEqZero
import Definitions.hex_7f.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PeriodRingBaseChangeFromUniversalStatement
import Definitions.hex_fe.hex_21.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PeriodRingUniversalProperty
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry DividedPowers GroundTheory.PAdicHodge GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.PAlg CrystallineSemistableComparison.B
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AcrUniv
variable {R S T C B : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing C] [CommRing B]
  [Algebra R S] [Algebra R T] [Algebra R C] [Algebra S C] [Algebra T C]
  [IsScalarTower R S C] [IsScalarTower R T C]
open TensorProduct

theorem GlobalTheory.CompanionTheory.AcrUniv.tens_desc (m n : ℕ)
    (hs : Function.Surjective (Algebra.TensorProduct.lift (IsScalarTower.toAlgHom R S C)
      (IsScalarTower.toAlgHom R T C) (fun _ _ => Commute.all _ _)))
    (hk : ∀ z : S ⊗[R] T, Algebra.TensorProduct.lift (IsScalarTower.toAlgHom R S C)
      (IsScalarTower.toAlgHom R T C) (fun _ _ => Commute.all _ _) z = 0 ↔
        z ∈ Ideal.span {(m : S ⊗[R] T) ^ n})
    (u : S →+* B) (v : T →+* B) (huv : ∀ r, u (algebraMap R S r) = v (algebraMap R T r))
    (hm : (m : B) ^ n = 0) :
    ∃ f : C →+* B, (∀ s, f (algebraMap S C s) = u s) ∧ ∀ t, f (algebraMap T C t) = v t := by sorry
