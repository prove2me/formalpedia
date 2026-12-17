-- Prove2me | Theorems.hex_9a.hex_e9.Thm_RootFieldNumerics_Rig_step_coeff
-- name    : RootFieldNumerics.Rig.step_coeff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:14:41.500646+00:00
-- url     : https://prove2.me/theorems/9ae96b13-271d-5c2b-b42e-bc9325763dea
-- title:
--   Rig: step coeff
-- statement:
--   The Rig construction uses the step coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/GenRigidOf.lean#L18-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/GenRigidOf.lean#L18-L33

import Definitions.hex_99.hex_f8.Def_Development_WeilBound_CoreStatements_FlagImmersions_MemFlagOfRel
import Definitions.hex_7c.hex_3e.Def_Development_WeilBound_CoreStatements_FlagImmersions_OfForall
import Definitions.hex_14.hex_99.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenLatticeVectorBundle
import Definitions.hex_d3.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelPullbackCorrespondence
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
import Definitions.hex_24.hex_05.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GramMatrixTwoFrames
import Definitions.hex_99.hex_22.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_InteriorPointLatticeDataStatement
import Definitions.hex_2a.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CuspCorrespondenceBoundStatement
import Definitions.hex_c1.hex_ed.Def_Development_WeilBound_CoreStatements_FlagImmersions_GenRigidOf
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open RootFieldNumerics RootFieldNumerics.Rig
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp

theorem RootFieldNumerics.Rig.step_coeff {Ω : Type} [Field Ω] {L : Type} [AddCommGroup L] [Module Ω L] (A : Subring Ω) {m : ℕ} {b : Fin m → L}
    (hli : LinearIndependent Ω b) {e : L} (hs : e ∈ Submodule.span A (Set.range b)) {k : ℕ} (hm : e ∈ flagStep Ω b k) :
    ∃ a : Fin m → A, e = ∑ j, (a j : Ω) • b j ∧ ∀ j : Fin m, k ≤ j → (a j : Ω) = 0 := by sorry
