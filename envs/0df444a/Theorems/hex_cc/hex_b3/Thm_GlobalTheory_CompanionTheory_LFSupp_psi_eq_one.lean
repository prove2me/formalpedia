-- Prove2me | Theorems.hex_cc.hex_b3.Thm_GlobalTheory_CompanionTheory_LFSupp_psi_eq_one
-- name    : GlobalTheory.CompanionTheory.LFSupp.psi_eq_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:04:47.704432+00:00
-- url     : https://prove2.me/theorems/ccb375e2-d855-5f78-af2c-0144cfd8aff6
-- title:
--   LFSupp: psi eq one
-- statement:
--   The LFSupp construction uses the psi eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalFunctionalSectionSupport.lean#L53-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalFunctionalSectionSupport.lean#L53-L73

import Mathlib
import Definitions.hex_20.hex_73.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_GaugeTopology_SSmoothW
import Definitions.hex_6f.hex_14.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFunctionalSectionSupport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LFSupp
open ValuativeRel NNReal
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem GlobalTheory.CompanionTheory.LFSupp.psi_eq_one {ψ : AddChar F Circle} {W : GL (Fin 3) F → ℂ}
    (hW : ∀ x y z g, W (Ad3.uni x y z * g) = (ψ (x + z) : ℂ) * W g)
    {U : Set (GL (Fin 3) F)} (hU : ∀ g, ∀ u ∈ U, W (g * u) = W g) {m : ℕ}
    (hm : (GLnLocal.congruenceSubgroup F 3 m : Set (GL (Fin 3) F)) ⊆ U) (a b : Fˣ)
    {k : GL (Fin 3) F} (hk : k ∈ GLnLocal.integralGL F 3) {x z : F}
    (hx : valuation F x ≤ valuation F (GLnLocal.uniformizer F : F) ^ m)
    (hz : valuation F z ≤ valuation F (GLnLocal.uniformizer F : F) ^ m)
    (h : W (Ad3.dg (a * b) b 1 * k) ≠ 0) : ψ ((a : F) * x + (b : F) * z) = 1 := by sorry
