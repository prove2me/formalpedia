-- Prove2me | Theorems.hex_a8.hex_53.Thm_PositivityTheory_HtPt_Rd_adjoin_decomp
-- name    : PositivityTheory.HtPt.Rd.adjoin_decomp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T00:21:12.577891+00:00
-- url     : https://prove2.me/theorems/a8539ddd-0888-5e8d-b951-ea21dc10cbaf
-- title:
--   Rd: adjoin decomp
-- statement:
--   The Rd construction uses the adjoin decomp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/RdNonunit.lean#L28-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/RdNonunit.lean#L28-L65

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_c1.hex_dc.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_PowCongr
import Definitions.hex_aa.hex_ff.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RdBase
import Definitions.hex_49.hex_94.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_StableHopfOrderFundamentalCharacterStatement
import Definitions.hex_b6.hex_79.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_StableHopfOrderSubgroupTranslationStatement
import Definitions.hex_a3.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_CharacterIdealPrincipalEigenStatement
import Definitions.hex_1e.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FundamentalIdealFrobeniusProductStatement
import Definitions.hex_8e.hex_57.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RdNonunit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open scoped Matrix
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Rd
variable {C : Type} [Field C] {R : Type} [CommRing R] [Algebra R C]

theorem PositivityTheory.HtPt.Rd.adjoin_decomp (p : ℕ) {N : Type} [AddCommGroup N] {M : Submodule R (N → C)}
    (hone : (1 : N → C) ∈ M) (hmul : ∀ a ∈ M, ∀ b ∈ M, a * b ∈ M) (hint : M ≤ intFun R N)
    {g : N → C} (hg : g ∈ Algebra.adjoin R ((afFun p M : Submodule R (N → C)) : Set (N → C))) :
    ∃ r : R, ∃ h ∈ afFun p M ⊓ augIdeal M, ∃ w ∈ sqIdeal (augIdeal M),
      g = r • (1 : N → C) + h + w := by sorry
