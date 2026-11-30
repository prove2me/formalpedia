-- Prove2me | Theorems.hex_d5.hex_68.Thm_GlobalTheory_CompanionTheory_EisTestFun_ideleModule_ofFinite
-- name    : GlobalTheory.CompanionTheory.EisTestFun.ideleModule_ofFinite
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:03:09.760333+00:00
-- url     : https://prove2.me/theorems/d5681c5b-a323-44b4-bb66-d93804383caa
-- title:
--   Eis Test Fun: idele Module of Finite
-- statement:
--   The Eis Test Fun construction uses the idele Module of Finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InfiniteModuleOfFinite.lean#L21-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InfiniteModuleOfFinite.lean#L21-L23

import Mathlib
import Definitions.hex_e0.hex_41.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_UnitTestFunctions_LiftUnit
import Definitions.hex_22.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InfiniteModuleOfFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Filter Topology
open GroundTheory.Global GroundTheory.Automorphic GroundTheory.Global.IdeleGroup
open PositivityTheory.RgEis PositivityTheory.RgEis.TF
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisTestFun
variable {k : Type} [Field k] [NumberField k]

theorem GlobalTheory.CompanionTheory.EisTestFun.ideleModule_ofFinite (b : (FiniteAdeleRing (𝓞 k) k)ˣ) :
    (ideleModule k (ofFinite b) : ℝ) = finiteModule (ofFinite b) := by sorry
