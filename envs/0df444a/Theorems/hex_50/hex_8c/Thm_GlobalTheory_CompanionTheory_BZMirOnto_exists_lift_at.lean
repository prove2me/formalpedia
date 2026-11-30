-- Prove2me | Theorems.hex_50.hex_8c.Thm_GlobalTheory_CompanionTheory_BZMirOnto_exists_lift_at
-- name    : GlobalTheory.CompanionTheory.BZMirOnto.exists_lift_at
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T07:14:00.117389+00:00
-- url     : https://prove2.me/theorems/508c1d42-c699-5d05-939b-1e4b3028ebaa
-- title:
--   BZMir Onto: exists lift at
-- statement:
--   The BZMir Onto construction uses the exists lift at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsOpenFixedOfSubgroup.lean#L130-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsOpenFixedOfSubgroup.lean#L130-L167

import Mathlib
import Definitions.hex_ca.hex_28.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_TwistedKernels_ExPhiPlusOnto
import Definitions.hex_a0.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousMirProj
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_8f.hex_e4.Def_GroundTheory_AutomorphicForms_LocallyProfinite
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_cf.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsOpenFixedOfSubgroup
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.BZMir GlobalTheory.BZMir.Fun Matrix Topology
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZMirOnto
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {W W' : Type} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']

theorem GlobalTheory.CompanionTheory.BZMirOnto.exists_lift_at (H : Subgroup G) (hH : IsClosed (H : Set G)) (ρ : Representation ℂ H W)
    (ρ' : Representation ℂ H W') (f : W →ₗ[ℂ] W') (hsurj : Function.Surjective f)
    (hf : ∀ x w, f (ρ x w) = ρ' x (f w))
    (hstab : ∀ w, f w ≠ 0 → ∃ S : Subgroup H, IsOpen (S : Set H) ∧ ∀ s ∈ S, ρ' s (f w) = f w → ρ s w = w)
    (K : Subgroup G) (hKc : IsCompact (K : Set G)) (c : G) (y : W')
    (hy : ∀ a : H, ∀ x ∈ K, (a : G) = c * x * c⁻¹ → ρ' a y = y) :
    ∃ w, f w = y ∧ ∀ a : H, ∀ x ∈ K, (a : G) = c * x * c⁻¹ → ρ a w = w := by sorry
