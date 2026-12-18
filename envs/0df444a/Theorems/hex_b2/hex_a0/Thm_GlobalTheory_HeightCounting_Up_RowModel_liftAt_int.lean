-- Prove2me | Theorems.hex_b2.hex_a0.Thm_GlobalTheory_HeightCounting_Up_RowModel_liftAt_int
-- name    : GlobalTheory.HeightCounting.Up.RowModel.liftAt_int
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T09:28:47.671122+00:00
-- url     : https://prove2.me/theorems/b2a0a3b9-611f-57f2-9c9c-7787517f9577
-- title:
--   Row Model: lift At int
-- statement:
--   The Row Model construction uses the lift At int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/InfinitesimalCharacterReference.lean#L158-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/InfinitesimalCharacterReference.lean#L158-L180

import Mathlib
import Definitions.hex_ea.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CenLocOfCenReal
import Definitions.hex_ab.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DirectSumCancelRight
import Definitions.hex_82.hex_89.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousNormFin
import Definitions.hex_74.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_InfinitesimalCharacterReference
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up GlobalTheory.HeightCounting.Up.RowModel
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.L2 Formalism.L2.Host Formalism.IndefR.NX ReciprocityTheory.Aut Formalism.AUTREP NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting
  GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.HeightCounting GlobalTheory.IndefiniteRowSideFullHecke.CMTypeEmbeddings
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

theorem GlobalTheory.HeightCounting.Up.RowModel.liftAt_int {D : D7} {Rw : RowSide D} {j : ℕ} {σ : D.what₂.FT} {π : D.nbc.AU j} {μ : D.naut.CG 1}
    (h : LiftAt D Rw j σ π μ) (τ : D.what₂.Tau) : ∀ z ∈ D.naut.infG μ (GlobalTheory.IndefiniteRowSideFullHecke.CMTypeEmbeddings.embTau D τ), ∃ n : ℤ, z = n := by sorry
