-- Prove2me | Theorems.hex_a2.hex_a3.Thm_GlobalTheory_CompanionTheory_EisCore_modPow_differentiable
-- name    : GlobalTheory.CompanionTheory.EisCore.modPow_differentiable
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T09:42:46.843668+00:00
-- url     : https://prove2.me/theorems/a2a3bd8d-1580-4aad-9edb-283fbeaf55d6
-- title:
--   Eis Core: mod Pow differentiable
-- statement:
--   The Eis Core construction uses the mod Pow differentiable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PrincipalIdentityAssembly.lean#L54-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PrincipalIdentityAssembly.lean#L54-L56

import Mathlib
import Definitions.hex_f0.hex_c1.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_MirabolicGenerators_SideUnfold
import Definitions.hex_c6.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PrincipalIdentityAssembly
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
open scoped NumberField.AdeleRing
open PositivityTheory.RgEis PositivityTheory.RgEis.MG GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.GodementSection
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisCore
variable {k : Type} [Field k] [NumberField k]

theorem GlobalTheory.CompanionTheory.EisCore.modPow_differentiable (x : IdeleGroup k) : Differentiable ℂ (modPow x) := by sorry
