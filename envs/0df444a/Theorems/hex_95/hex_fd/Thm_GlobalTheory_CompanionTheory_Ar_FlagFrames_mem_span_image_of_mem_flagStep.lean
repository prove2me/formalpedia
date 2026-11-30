-- Prove2me | Theorems.hex_95.hex_fd.Thm_GlobalTheory_CompanionTheory_Ar_FlagFrames_mem_span_image_of_mem_flagStep
-- name    : GlobalTheory.CompanionTheory.Ar.FlagFrames.mem_span_image_of_mem_flagStep
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T09:51:15.303158+00:00
-- url     : https://prove2.me/theorems/95fd7674-357f-5d06-aff6-bed7c53b710c
-- title:
--   Flag Frames: mem span image of mem flag Step
-- statement:
--   The Flag Frames construction uses the mem span image of mem flag Step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsFlagBasisAtStalk.lean#L84-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsFlagBasisAtStalk.lean#L84-L104

import Mathlib
import Definitions.hex_65.hex_13.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsSubFibreSubFib
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_26.hex_23.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FinrankFiniteFlatTorsionSubschemeEqCardPoints
import Definitions.hex_70.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsConstStalk
import Definitions.hex_03.hex_00.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenspaceDecompositionInternalStatement
import Definitions.hex_c5.hex_18.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsFlagBasisAtStalk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagFrames

theorem GlobalTheory.CompanionTheory.Ar.FlagFrames.mem_span_image_of_mem_flagStep {Ω : Type} [Field Ω] (R : Subring Ω) {Li : Type} [AddCommGroup Li]
    [Module Ω Li] {r : ℕ} (b : Fin r → Li) (hli : LinearIndependent Ω b) (i : ℕ) {e : Li}
    (h1 : e ∈ flagStep Ω b i) (h2 : e ∈ Submodule.span R (Set.range b)) :
    e ∈ Submodule.span R (b '' {k | (k : ℕ) < i}) := by sorry
