-- Prove2me | Theorems.hex_c3.hex_f9.Thm_GlobalTheory_CompanionTheory_Ar_HT_Lagr_tateMap_dualHom_bidual
-- name    : GlobalTheory.CompanionTheory.Ar.HT.Lagr.tateMap_dualHom_bidual
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T09:46:41.25547+00:00
-- url     : https://prove2.me/theorems/c3f950a7-c7c8-59c9-b461-fa3346e9ec64
-- title:
--   Lagr: tate Map dual Hom bidual
-- statement:
--   The Lagr construction uses the tate Map dual Hom bidual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/TateMapDualHomBidual.lean#L125-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/TateMapDualHomBidual.lean#L125-L140

import Mathlib
import Definitions.hex_ad.hex_a8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_IsPolLatticePlane
import Definitions.hex_bc.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DvdMulOfGroupLikeVal
import Definitions.hex_64.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TateMapDualHomBidual
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory TensorProduct GlobalTheory GlobalTheory.PDivGroup WithConv
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HT GlobalTheory.CompanionTheory.Ar.HT.Lagr
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O]

theorem GlobalTheory.CompanionTheory.Ar.HT.Lagr.tateMap_dualHom_bidual (C : Type) [Field C] [Algebra O C] [IsIntegrallyClosedIn O C]
    [IsAlgClosed C] [CharZero C] [IsDomain O] [Algebra ℤ_[p] O] (hp : (p : O) ≠ 0)
    (G : PDivGroup p O) (lam : G ⟶ G.dual) (μ : (mu p O).Tate)
    (B : O ⊗[ℤ_[p]] G.Tate →ₗ[O] O ⊗[ℤ_[p]] G.Tate →ₗ[O] O)
    (hB : ∀ x y : G.Tate, ∃ a : ℤ_[p], pairing G O y (tateMap G G.dual O lam x) = a • μ ∧
      B (1 ⊗ₜ x) (1 ⊗ₜ y) = algebraMap ℤ_[p] O a)
    (hskew : ∀ x y, B x y = - B y x) (t : G.Tate) :
    tateMap _ _ O (dualHom G G.dual lam) (tateMap G G.dual.dual O G.bidual.hom t) =
      - tateMap G G.dual O lam t := by sorry
