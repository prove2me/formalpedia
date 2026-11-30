-- Prove2me | Theorems.hex_5c.hex_1e.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_lift_partner
-- name    : Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork.lift_partner
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:45:04.116857+00:00
-- url     : https://prove2.me/theorems/5c1e3a11-1cac-58c7-9bea-381d2b93e04e
-- title:
--   Theta Mbe0 GWork: lift partner
-- statement:
--   The Theta Mbe0 GWork construction uses the lift partner property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/UnitaryGramLifts/LiftMemHead.lean#L94-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/UnitaryGramLifts/LiftMemHead.lean#L94-L178

import Definitions.hex_d0.hex_ea.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_DeterminantUnitTheta_GSteps
import Definitions.hex_da.hex_7d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitaryGramLifts_LiftMemHead
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.L2.SG.LocalCountModules.LocCntCommon
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocalCountModules Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork
variable {R : Type} [CommRing R] {r : ℕ}

theorem Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork.lift_partner (σ : R →+* R) (Z₁ Z₂ Zσ₁ Zσ₂ : Matrix (Fin (r + 1)) (Fin (r + 1)) R)
    (ε : R) (hs₁ : Zσ₁ = -lstar σ Z₁ + ε • liftE r) (hs₂ : Zσ₂ = -lstar σ Z₂ + ε • liftE r)
    (hc₁ : ∀ A B : Matrix (Fin (r + 1)) (Fin (r + 1)) R, Z₁ * A = Z₁ * B → A = B)
    (hc₂ : ∀ A B : Matrix (Fin (r + 1)) (Fin (r + 1)) R, Z₂ * A = Z₂ * B → A = B)
    (P Q P₂ Q₂ K K' : Matrix (Fin (r + 1)) (Fin (r + 1)) R)
    (h1 : P * Z₁ = Z₂ * Q) (h2 : P₂ * Z₂ = Z₁ * Q₂) (hK : P₂ * P = 1 + Z₁ * K) (hK' : P * P₂ = 1 + Z₂ * K')
    (hPl : ∀ i, P i (Fin.last r) = if i = Fin.last r then 1 else 0)
    (hP₂l : ∀ i, P₂ i (Fin.last r) = if i = Fin.last r then 1 else 0)
    (hQl : ∀ j, Q (Fin.last r) j = if j = Fin.last r then 1 else 0)
    (hQ₂l : ∀ j, Q₂ (Fin.last r) j = if j = Fin.last r then 1 else 0)
    (hKc : ∀ i, K i (Fin.last r) = 0) (hK'c : ∀ i, K' i (Fin.last r) = 0) :
    ∃ γ' : IsoMbe Zσ₁ Zσ₂,
      (∀ w, γ'.1 (Submodule.Quotient.mk w) = Submodule.Quotient.mk ((lstar σ Q₂).mulVec w)) ∧
      ∀ w : Fin (r + 1) → R, ∃ m : Fin (r + 1) → R, m (Fin.last r) = 0 ∧
        (lstar σ Q).mulVec ((lstar σ Q₂).mulVec w) = w + Zσ₁.mulVec m := by sorry
