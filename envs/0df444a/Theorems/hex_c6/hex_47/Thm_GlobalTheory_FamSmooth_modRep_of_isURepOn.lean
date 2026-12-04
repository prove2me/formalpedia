-- Prove2me | Theorems.hex_c6.hex_47.Thm_GlobalTheory_FamSmooth_modRep_of_isURepOn
-- name    : GlobalTheory.FamSmooth.modRep_of_isURepOn
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T20:54:52.342148+00:00
-- url     : https://prove2.me/theorems/c6474d3b-b517-573d-9bfa-f71875801aa0
-- title:
--   Fam Smooth: mod Rep of is URep On
-- statement:
--   The Fam Smooth construction uses the mod Rep of is URep On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SmoothVecHeadOfDerivativeFamily.lean#L152-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SmoothVecHeadOfDerivativeFamily.lean#L152-L156

import Mathlib
import Definitions.hex_ca.hex_91.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothVectorsModerateGrowthSmoothFrechetRep
import Definitions.hex_6e.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SmoothVecHeadOfDerivativeFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.LowTypeDetermined GlobalTheory.TypeSum GlobalTheory.TypeSum.SmoothFrechet
open scoped ContDiff
open GlobalTheory GlobalTheory.FamSmooth
variable {n k : ℕ}

theorem GlobalTheory.FamSmooth.modRep_of_isURepOn {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {σ : Mx n → (H →L[ℂ] H)} (hσ : IsURepOn (UJset ε) σ) : ModRep ε σ := by sorry
