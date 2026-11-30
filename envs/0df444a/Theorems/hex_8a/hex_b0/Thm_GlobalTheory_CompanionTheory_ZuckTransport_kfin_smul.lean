-- Prove2me | Theorems.hex_8a.hex_b0.Thm_GlobalTheory_CompanionTheory_ZuckTransport_kfin_smul
-- name    : GlobalTheory.CompanionTheory.ZuckTransport.kfin_smul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-25T05:57:30.777067+00:00
-- url     : https://prove2.me/theorems/8ab046d9-7450-43dc-b2b0-df75e97b0949
-- title:
--   Zuck Transport: kfin smul
-- statement:
--   The Zuck Transport construction uses the kfin smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/ZuckermanHypothesis.lean#L26-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/ZuckermanHypothesis.lean#L26-L30

import Mathlib
import Definitions.hex_ce.hex_b6.Def_CompanionTheory_AutomorphicTheory_ZuckermanCommutation_CapelliEigenvalues_BetaAtInfinityZero
import Definitions.hex_a2.hex_65.Def_CompanionTheory_AutomorphicTheory_ZuckermanCommutation_ZuckermanFunctors_IsSimpleFam
import Definitions.hex_96.hex_91.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ZuckermanHypothesis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory.Zuck BranchingSupport Matrix Finset
open scoped InnerProductSpace Kronecker
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ZuckTransport
open PI.UpqRep CompanionTheory.LimBd.SchurHpk
variable {k r : ℕ} {ε : Fin (2 * r + k + 1) → Bool}

theorem GlobalTheory.CompanionTheory.ZuckTransport.kfin_smul {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {σ : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ → (H →L[ℂ] H)} {v : H} (c : ℂ)
    (hv : IsKFinHpk (k := k) (r := r) σ v) : IsKFinHpk (k := k) (r := r) σ (c • v) := by sorry
