-- Prove2me | Theorems.hex_89.hex_c7.Thm_GlobalTheory_CompanionTheory_PerfFil_mem_crystalline_filtration_iff_span
-- name    : GlobalTheory.CompanionTheory.PerfFil.mem_crystalline_filtration_iff_span
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T05:04:18.567206+00:00
-- url     : https://prove2.me/theorems/89c75d76-58c9-5073-88ec-00489e96a6ab
-- title:
--   Perf Fil: mem crystalline filtration iff span
-- statement:
--   The Perf Fil construction uses the mem crystalline filtration iff span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CrystallineFiltrationSpanDividedPowers.lean#L83-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CrystallineFiltrationSpanDividedPowers.lean#L83-L99

import Mathlib
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
import Definitions.hex_e1.hex_76.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_GaloisTwistIdentitySection
import Definitions.hex_0b.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CrystallineFiltrationSpanDividedPowers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.PAlg
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PerfFil
variable {l : ℕ} [Fact l.Prime] (A : PAlg l)

theorem GlobalTheory.CompanionTheory.PerfFil.mem_crystalline_filtration_iff_span {l : ℕ} [Fact l.Prime] (A : PAlg l) (r : ℕ) (z : A.Acr0) :
    z ∈ A.Fil0 r ↔ z ∈ Submodule.span A.W {z : A.Acr0 | ∃ k, r ≤ k ∧ z = A.dxi0 k} := by sorry
