-- Prove2me | Theorems.hex_b8.hex_e4.Thm_GlobalTheory_CompanionTheory_SplitTwo_map_thetaR
-- name    : GlobalTheory.CompanionTheory.SplitTwo.map_thetaR
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:24:35.149174+00:00
-- url     : https://prove2.me/theorems/b8e46c39-4358-5916-8caf-952f82dba48b
-- title:
--   Split Two: map theta R
-- statement:
--   The Split Two construction uses the map theta R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/T2SpaceFiniteAdeleRingCmField.lean#L75-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/T2SpaceFiniteAdeleRingCmField.lean#L75-L84

import Mathlib
import Definitions.hex_0a.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_NonEllFlag
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_47.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_T2SpaceFiniteAdeleRingCmField
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SplitTwo
variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C] {n : ℕ}
variable [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
variable (q : A ≃+* (B × B) × C) (hq : Continuous q) (hq' : Continuous q.symm)

theorem GlobalTheory.CompanionTheory.SplitTwo.map_thetaR {R S : Type} [CommRing R] [CommRing S] (p : R →+* S) (σ : R →+* R) (τ : S →+* S)
    (h : ∀ x, p (σ x) = τ (p x)) (g : GL (Fin n) R) :
    GeneralLinearGroup.map p (thetaR σ n g) = thetaR τ n (GeneralLinearGroup.map p g) := by sorry
