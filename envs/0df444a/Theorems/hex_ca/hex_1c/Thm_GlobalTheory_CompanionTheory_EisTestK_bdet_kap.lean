-- Prove2me | Theorems.hex_ca.hex_1c.Thm_GlobalTheory_CompanionTheory_EisTestK_bdet_kap
-- name    : GlobalTheory.CompanionTheory.EisTestK.bdet_kap
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:01:43.958616+00:00
-- url     : https://prove2.me/theorems/ca1c3c6c-a2f4-53dc-8e66-7a373ff6c9e1
-- title:
--   Eis Test K: bdet kap
-- statement:
--   The Eis Test K construction uses the bdet kap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TestFunctionSphericalK.lean#L80-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TestFunctionSphericalK.lean#L80-L90

import Mathlib
import Definitions.hex_f0.hex_c1.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_MirabolicGenerators_SideUnfold
import Definitions.hex_c0.hex_82.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TestFunctionSphericalK
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped NumberField.AdeleRing Pointwise
open PositivityTheory.RgEis PositivityTheory.RgEis.MG GroundTheory.Global GroundTheory.Automorphic
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisTestK
variable {k : Type} [Field k] [NumberField k] {ι : Type} [Fintype ι] [DecidableEq ι] {G : Type} [Group G]

theorem GlobalTheory.CompanionTheory.EisTestK.bdet_kap (π : G →* GL ι 𝔸[k]) (d : ι → IdeleGroup k) (i : ι) (g : G) :
    bdet ({i} : Set ι) (kap π d g) = bdet ({i} : Set ι) (π g) := by sorry
