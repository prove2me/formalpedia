-- Prove2me | Theorems.hex_b2.hex_20.Thm_GlobalTheory_ExtValueGroup_log_w_rat
-- name    : GlobalTheory.ExtValueGroup.log_w_rat
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-07T18:39:14.916683+00:00
-- url     : https://prove2.me/theorems/b220250b-fabe-56b5-a287-61e7638f04d4
-- title:
--   Ext Value Group: log w rat
-- statement:
--   The Ext Value Group construction uses the log w rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LogAbsoluteValueRational.lean#L60-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LogAbsoluteValueRational.lean#L60-L82

import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_d1.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LogAbsoluteValueRational
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.ProjVar GlobalTheory.TrueGeo Formalism.BasicNotions
open GlobalTheory GlobalTheory.ExtValueGroup

theorem GlobalTheory.ExtValueGroup.log_w_rat (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (e : Ext v)
    (α : AlgebraicClosure F) (hα : α ≠ 0) :
    ∃ (m : ℕ) (z : ℤ), 0 < m ∧
      (m : ℝ) * Real.log (e.w α) = (z : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ) := by sorry
