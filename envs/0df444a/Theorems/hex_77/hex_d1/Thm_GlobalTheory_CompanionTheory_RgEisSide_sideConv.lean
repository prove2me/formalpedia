-- Prove2me | Theorems.hex_77.hex_d1.Thm_GlobalTheory_CompanionTheory_RgEisSide_sideConv
-- name    : GlobalTheory.CompanionTheory.RgEisSide.sideConv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:01:58.183121+00:00
-- url     : https://prove2.me/theorems/77d153c6-5c1e-50a7-942d-2b822aa10406
-- title:
--   Rg Eis Side: side Conv
-- statement:
--   The Rg Eis Side construction uses the side Conv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SideTermConvergence.lean#L76-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SideTermConvergence.lean#L76-L147

import Mathlib
import Definitions.hex_f0.hex_c1.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_MirabolicGenerators_SideUnfold
import Definitions.hex_2a.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SideTermConvergence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.RgEis PositivityTheory.RgEis.MG
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped NumberField.AdeleRing
open GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.GodementSection
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgEisSide
variable {G : Type} [Group G] [TopologicalSpace G]
  {k : Type} [Field k] [NumberField k] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.CompanionTheory.RgEisSide.sideConv : EpConv → TestSph → Lines → Term → SideConv := by sorry
