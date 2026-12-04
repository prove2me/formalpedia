-- Prove2me | Theorems.hex_8b.hex_70.Thm_PositivityTheory_Rg_Rs_JExpNegGlue_dec_smul
-- name    : PositivityTheory.Rg.Rs.JExpNegGlue.dec_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T10:40:21.722439+00:00
-- url     : https://prove2.me/theorems/8b706044-018b-5b84-83a3-71d0e5ceb194
-- title:
--   JExp Neg Glue: dec smul
-- statement:
--   The JExp Neg Glue construction uses the dec smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/ExponentialNegativity/ExponentialGluing/DecTranslate.lean#L52-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/ExponentialNegativity/ExponentialGluing/DecTranslate.lean#L52-L60

import Definitions.hex_ee.hex_1f.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_ExpNegGlue
import Definitions.hex_49.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableOnFundamentalDomain
import Definitions.hex_cf.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsLeftInvariantOfIsAutForm
import Definitions.hex_a1.hex_27.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_ExponentialGluing_DecTranslate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Filter Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.JExpNegGlue
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [LocallyCompactSpace G] [T2Space G]
variable (μ : Measure G) [μ.IsHaarMeasure] (ρ : ℝ) (a : ℝ → G)

theorem PositivityTheory.Rg.Rs.JExpNegGlue.dec_smul (c : ℂ) {H : G → ℂ} (h : Dec μ ρ a H) : Dec μ ρ a (c • H) := by sorry
