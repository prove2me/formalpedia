-- Prove2me | Theorems.hex_61.hex_a6.Thm_GlobalTheory_CompanionTheory_SplitTwo_map_twCent
-- name    : GlobalTheory.CompanionTheory.SplitTwo.map_twCent
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:24:32.749136+00:00
-- url     : https://prove2.me/theorems/61a61773-bf8c-53d1-a884-3304f4528083
-- title:
--   Split Two: map tw Cent
-- statement:
--   The Split Two construction uses the map tw Cent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/T2SpaceFiniteAdeleRingCmField.lean#L93-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/T2SpaceFiniteAdeleRingCmField.lean#L93-L115

import Mathlib
import Definitions.hex_0a.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_NonEllFlag
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_47.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_T2SpaceFiniteAdeleRingCmField
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod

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

theorem GlobalTheory.CompanionTheory.SplitTwo.map_twCent (σ : A →+* A) (τ : B →+* B) (ρ : C →+* C)
    (h₁ : ∀ x, q₁ q (σ x) = τ (q₁ q x)) (h₂ : ∀ x, q₂ q (σ x) = τ (q₂ q x))
    (h₃ : ∀ x, q₃ q (σ x) = ρ (q₃ q x)) (δ : GL (Fin n) A) :
    (twCent (thetaR σ n) δ).map (glQ q hq hq').toMonoidHom =
      ((twCent (thetaR τ n) (glQ q hq hq' δ).1.1).prod (twCent (thetaR τ n) (glQ q hq hq' δ).1.2)).prod
        (twCent (thetaR ρ n) (glQ q hq hq' δ).2) := by sorry
