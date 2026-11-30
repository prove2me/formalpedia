-- Prove2me | Theorems.hex_87.hex_6d.Thm_PositivityTheory_HtPt_Famproj_exists_smul_mem
-- name    : PositivityTheory.HtPt.Famproj.exists_smul_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:43:56.481318+00:00
-- url     : https://prove2.me/theorems/876d2feb-02fb-56de-803e-6b9da5559e82
-- title:
--   Famproj: exists smul mem
-- statement:
--   The Famproj construction uses the exists smul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/FamprojAlg.lean#L41-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/FamprojAlg.lean#L41-L65

import Mathlib
import Definitions.hex_09.hex_d5.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LeadMinor
import Definitions.hex_ba.hex_e4.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FamprojAlg
import Theorems.hex_d6.hex_99.Thm_GlobalTheory_CompanionTheory_Ar_HT_LatBasic_exists_smul_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Famproj
open NumberField GlobalTheory.CompanionTheory.Ar.HT
variable {A Ω V : Type} [CommRing A] [Field Ω] [Algebra A Ω] [AddCommGroup V] [Module Ω V] [Module A V]
  [IsScalarTower A Ω V]

theorem PositivityTheory.HtPt.Famproj.exists_smul_mem (m : Ideal A) [hm : m.IsPrime] (R : Subring Ω)
    (hR : ∀ r ∈ R, ∃ t ∉ m, ∃ a : A, algebraMap A Ω t * r = algebraMap A Ω a) (M : Submodule A V) {x : V}
    (hx : x ∈ Submodule.span R (M : Set V)) : ∃ t ∉ m, t • x ∈ M := by sorry
