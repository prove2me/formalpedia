-- Prove2me | Theorems.hex_72.hex_61.Thm_GlobalTheory_CompanionTheory_Ar_Top_FlDeg_LinDeg_exists_single_notMem
-- name    : GlobalTheory.CompanionTheory.Ar.Top.FlDeg.LinDeg.exists_single_notMem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T09:06:00.822553+00:00
-- url     : https://prove2.me/theorems/7261fa6c-ba6e-5a46-a983-f2a92e288f1a
-- title:
--   Lin Deg: exists single not Mem
-- statement:
--   The Lin Deg construction uses the exists single not Mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/FieldIntersectionLinearDegreeOne.lean#L276-L289
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/FieldIntersectionLinearDegreeOne.lean#L276-L289

import Mathlib
import Definitions.hex_74.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_IsChainFirst
import Definitions.hex_48.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_InhDivCycleOfSuppEmpty
import Definitions.hex_8a.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FieldIntersectionLinearDegreeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Top.FlDeg GlobalTheory.CompanionTheory.Ar.Top.FlDeg.LinDeg
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1
variable {F : Type*} [Field F] {K : Type*} [Fintype K] {ι : K → Type*} [∀ k, Fintype (ι k)]

theorem GlobalTheory.CompanionTheory.Ar.Top.FlDeg.LinDeg.exists_single_notMem [DecidableEq (Σ k, ι k)] (U : Submodule F ((Σ k, ι k) → F))
    (hd : 0 < Module.finrank F (((Σ k, ι k) → F) ⧸ U)) :
    ∃ q : Σ k, ι k, (Pi.single q (1 : F) : (Σ k, ι k) → F) ∉ U := by sorry
