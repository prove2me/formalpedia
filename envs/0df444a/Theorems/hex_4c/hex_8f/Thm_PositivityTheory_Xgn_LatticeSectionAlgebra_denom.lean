-- Prove2me | Theorems.hex_4c.hex_8f.Thm_PositivityTheory_Xgn_LatticeSectionAlgebra_denom
-- name    : PositivityTheory.Xgn.LatticeSectionAlgebra.denom
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:51:45.98047+00:00
-- url     : https://prove2.me/theorems/4c8f3f25-78f5-5335-8910-e7efd4916c3e
-- title:
--   Lattice Section Algebra: denom
-- statement:
--   The Lattice Section Algebra construction uses the denom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/LatticeSectionAlgebra.lean#L7-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/LatticeSectionAlgebra.lean#L7-L36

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

theorem PositivityTheory.Xgn.LatticeSectionAlgebra.denom {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] (R : Subalgebra o Ω) (Q : Type)
    (reg : Q → Subring Ω)
    (h3 : ∀ P : Ideal R, P.IsPrime → ∃ q, ∀ s : R, s ∉ P ↔ ((s : Ω) ≠ 0 ∧ (s : Ω)⁻¹ ∈ reg q))
    (h4 : ∀ q, ∀ a ∈ reg q, ∃ s ∈ R, s ≠ 0 ∧ s⁻¹ ∈ reg q ∧ s * a ∈ R)
    (g : Ω) (hg : g ∈ R) (a : Ω) (ha : ∀ q, g ≠ 0 → g⁻¹ ∈ reg q → a ∈ reg q) :
    ∃ n : ℕ, g ^ n * a ∈ R := by sorry
