-- Prove2me | Theorems.hex_6d.hex_fc.Thm_GlobalTheory_LieHt_SemiFib_full_herm_conj_rho
-- name    : GlobalTheory.LieHt.SemiFib.full_herm_conj_rho
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:59:36.171418+00:00
-- url     : https://prove2.me/theorems/6dfc238c-ca29-5430-84f9-a2fac04cd7b6
-- title:
--   Semi Fib: full herm conj rho
-- statement:
--   The Semi Fib construction uses the full herm conj rho property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemiFibrationLieLatticeFull.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemiFibrationLieLatticeFull.lean#L14-L16

import Mathlib
import Definitions.hex_e9.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecJets4
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_13.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsLeastHermLength
import Definitions.hex_75.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiFibLieLatticeFullStatement
import Definitions.hex_96.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianFamilyConjInvariantStatement
import Definitions.hex_a6.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiFibrationLieLatticeFull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory ReciprocityTheory.GeometryOfNumbersTheory ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.LieHt
open scoped ComplexOrder
open GlobalTheory GlobalTheory.LieHt GlobalTheory.LieHt.SemiFib

theorem GlobalTheory.LieHt.SemiFib.full_herm_conj_rho : ∀ (K : Type) [Field K] [NumberField K] (F : SemiFib K), Full F.lieLat ∧
    (∃ h, F.IsHerm h) ∧ (∀ h, F.IsHerm h → GlobalTheory.Published.ConjInv h) ∧ (0 < F.P₀.g → ∃ ρ, F.IsRho ρ ∧ ∀ σ, 0 < ρ σ) := by sorry
