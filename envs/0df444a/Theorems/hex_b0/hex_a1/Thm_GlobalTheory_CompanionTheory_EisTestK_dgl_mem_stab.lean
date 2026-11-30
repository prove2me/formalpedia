-- Prove2me | Theorems.hex_b0.hex_a1.Thm_GlobalTheory_CompanionTheory_EisTestK_dgl_mem_stab
-- name    : GlobalTheory.CompanionTheory.EisTestK.dgl_mem_stab
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:01:42.118706+00:00
-- url     : https://prove2.me/theorems/b0a15ab8-c1c5-5e53-a3be-dd0897fdb57f
-- title:
--   Eis Test K: dgl mem stab
-- statement:
--   The Eis Test K construction uses the dgl mem stab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TestFunctionSphericalK.lean#L54-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TestFunctionSphericalK.lean#L54-L57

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

theorem GlobalTheory.CompanionTheory.EisTestK.dgl_mem_stab (d : ι → IdeleGroup k) (i : ι) : dgl d ∈ stab 𝔸[k] ({i} : Set ι) := by sorry
