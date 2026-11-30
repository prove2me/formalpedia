-- Prove2me | Theorems.hex_a2.hex_06.Thm_PositivityTheory_Xgn_LatticeSectionAlgebra_unif
-- name    : PositivityTheory.Xgn.LatticeSectionAlgebra.unif
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:51:50.026131+00:00
-- url     : https://prove2.me/theorems/a206fcc5-bfe9-5c43-879f-956405a2c1a6
-- title:
--   Lattice Section Algebra: unif
-- statement:
--   The Lattice Section Algebra construction uses the unif property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/LatticeSectionAlgebra.lean#L38-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/LatticeSectionAlgebra.lean#L38-L45

import Mathlib
import Definitions.hex_8d.hex_29.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_FlagMinor
import Definitions.hex_ab.hex_73.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_LatticeSectionAlgebra
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Num
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.LatticeSectionAlgebra

theorem PositivityTheory.Xgn.LatticeSectionAlgebra.unif {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] (R : Subalgebra o Ω)
    {ι : Type} [Fintype ι] (g a : ι → Ω) (hg : ∀ i, g i ∈ R)
    (h : ∀ i, ∃ n : ℕ, g i ^ n * a i ∈ R) : ∃ n : ℕ, ∀ i, g i ^ n * a i ∈ R := by sorry
