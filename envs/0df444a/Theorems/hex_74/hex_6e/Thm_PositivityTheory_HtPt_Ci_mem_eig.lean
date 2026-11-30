-- Prove2me | Theorems.hex_74.hex_6e.Thm_PositivityTheory_HtPt_Ci_mem_eig
-- name    : PositivityTheory.HtPt.Ci.mem_eig
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T10:54:34.169458+00:00
-- url     : https://prove2.me/theorems/746ee05f-f4a1-5163-94a8-3aa5485d018d
-- title:
--   Ci: mem eig
-- statement:
--   The Ci construction uses the mem eig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/EigFrob.lean#L12-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/EigFrob.lean#L12-L14

import Mathlib
import Definitions.hex_47.hex_28.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsSplitGaussChars
import Definitions.hex_08.hex_4a.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GapCondExample
import Definitions.hex_15.hex_77.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DualLatticeDegreeNegStatement
import Definitions.hex_c8.hex_70.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_EigenProjectorsSplitActionStatement
import Definitions.hex_0d.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SubAndQuotientBundlesStatement
import Definitions.hex_92.hex_58.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_EigFrob
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Crv
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ci

theorem PositivityTheory.HtPt.Ci.mem_eig {K O V : Type} [Field K] [AddCommGroup V] [Module K V] {ρ : O → V →ₗ[K] V} {χ : O → K} {x : V} :
    x ∈ eig ρ χ ↔ ∀ a, ρ a x = χ a • x := by sorry
