-- Prove2me | Theorems.hex_89.hex_d0.Thm_GlobalTheory_CompanionTheory_EisTestK_kap_mem_stab_iff
-- name    : GlobalTheory.CompanionTheory.EisTestK.kap_mem_stab_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:01:42.499061+00:00
-- url     : https://prove2.me/theorems/89d0a248-dd43-5c2c-ae35-69c83b102c23
-- title:
--   Eis Test K: kap mem stab iff
-- statement:
--   The Eis Test K construction uses the kap mem stab iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TestFunctionSphericalK.lean#L59-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TestFunctionSphericalK.lean#L59-L68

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

theorem GlobalTheory.CompanionTheory.EisTestK.kap_mem_stab_iff (π : G →* GL ι 𝔸[k]) (d : ι → IdeleGroup k) (i : ι) (g : G) :
    kap π d g ∈ stab 𝔸[k] ({i} : Set ι) ↔ π g ∈ stab 𝔸[k] ({i} : Set ι) := by sorry
