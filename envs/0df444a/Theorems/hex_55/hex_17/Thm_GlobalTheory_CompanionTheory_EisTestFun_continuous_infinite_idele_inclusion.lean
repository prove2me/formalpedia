-- Prove2me | Theorems.hex_55.hex_17.Thm_GlobalTheory_CompanionTheory_EisTestFun_continuous_infinite_idele_inclusion
-- name    : GlobalTheory.CompanionTheory.EisTestFun.continuous_infinite_idele_inclusion
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:01:34.233934+00:00
-- url     : https://prove2.me/theorems/5517f3f4-2d2d-5aa6-972d-66ebfe357693
-- title:
--   Eis Test Fun: continuous infinite idele inclusion
-- statement:
--   The Eis Test Fun construction uses the continuous infinite idele inclusion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousInfiniteIdeleInclusion.lean#L18-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousInfiniteIdeleInclusion.lean#L18-L20

import Mathlib
import Definitions.hex_e0.hex_41.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_UnitTestFunctions_LiftUnit
import Definitions.hex_ad.hex_08.Def_GroundTheory_GlobalFields_TateThesis_GlobalZetaInfinite
import Definitions.hex_61.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousInfiniteIdeleInclusion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField NumberField.mixedEmbedding IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped NumberField.AdeleRing SchwartzMap Classical
set_option synthInstance.maxSize 1000
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisTestFun
open GroundTheory.Global GroundTheory.Automorphic GroundTheory.Global.IdeleGroup PositivityTheory.RgEis PositivityTheory.RgEis.TF
variable {k : Type} [Field k] [NumberField k]

theorem GlobalTheory.CompanionTheory.EisTestFun.continuous_infinite_idele_inclusion :
    Continuous (ofInfinite : (InfiniteAdeleRing k)ˣ → IdeleGroup k) := by sorry
