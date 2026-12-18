-- Prove2me | Theorems.hex_60.hex_50.Thm_GlobalTheory_NefSectionGrowth_toENat_rank_H0_nsmul
-- name    : GlobalTheory.NefSectionGrowth.toENat_rank_H0_nsmul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:30:15.527387+00:00
-- url     : https://prove2.me/theorems/6050b2b3-4678-52fe-bd41-b9c37b102df5
-- title:
--   Nef Section Growth: to ENat rank H0 nsmul
-- statement:
--   The Nef Section Growth construction uses the to ENat rank H0 nsmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NefSectionGrowthLeIntersection.lean#L18-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NefSectionGrowthLeIntersection.lean#L18-L21

import Mathlib
import Definitions.hex_76.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeVolSlopeOfTendsto
import Definitions.hex_f7.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NefSectionGrowthLeIntersection
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovHt.Link GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.Cartier GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NefSectionGrowth

theorem GlobalTheory.NefSectionGrowth.toENat_rank_H0_nsmul {F : Type} [Field F] (Y : Var F) (Δ : Y.Dv) (τ : ℕ) :
    Cardinal.toENat (Module.rank F (Y.H0 (τ • Δ))) = (lbH0 F (lbPow (Y.lb Δ) τ) : ℕ∞) := by sorry
