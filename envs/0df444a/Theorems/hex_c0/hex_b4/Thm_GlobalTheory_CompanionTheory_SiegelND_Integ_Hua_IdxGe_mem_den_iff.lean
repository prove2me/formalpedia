-- Prove2me | Theorems.hex_c0.hex_b4.Thm_GlobalTheory_CompanionTheory_SiegelND_Integ_Hua_IdxGe_mem_den_iff
-- name    : GlobalTheory.CompanionTheory.SiegelND.Integ.Hua.IdxGe.mem_den_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T16:06:39.735085+00:00
-- url     : https://prove2.me/theorems/c0b4cfce-60c8-58cc-9c5a-814e6dd78cf7
-- title:
--   Idx Ge: mem den iff
-- statement:
--   The Idx Ge construction uses the mem den iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DenominatorIndexBound.lean#L26-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DenominatorIndexBound.lean#L26-L36

import Mathlib
import Definitions.hex_26.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsLatIntVec
import Definitions.hex_11.hex_73.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DenominatorIndexBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SiegelND GlobalTheory.CompanionTheory.SiegelND.Integ GlobalTheory.CompanionTheory.SiegelND.Integ.Hua GlobalTheory.CompanionTheory.SiegelND.Integ.Hua.IdxGe
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.CompanionTheory.SiegelND.Integ.Hua GlobalTheory.CompanionTheory.SiegelND.Integ.Hua.HS
open scoped Matrix
variable {K : Type} [Field K] [NumberField K]

theorem GlobalTheory.CompanionTheory.SiegelND.Integ.Hua.IdxGe.mem_den_iff (x : K) (a : 𝓞 K) :
    a ∈ den K x ↔ (a : K) * x ∈ (1 : Submodule (𝓞 K) K) := by sorry
