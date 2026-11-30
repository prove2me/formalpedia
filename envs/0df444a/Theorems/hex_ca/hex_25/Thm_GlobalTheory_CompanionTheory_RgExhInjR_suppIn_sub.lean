-- Prove2me | Theorems.hex_ca.hex_25.Thm_GlobalTheory_CompanionTheory_RgExhInjR_suppIn_sub
-- name    : GlobalTheory.CompanionTheory.RgExhInjR.suppIn_sub
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-30T15:53:53.234261+00:00
-- url     : https://prove2.me/theorems/ca257fe6-964f-5e2f-ab9c-5cdddd54a14f
-- title:
--   Rg Exh Inj R: supp In sub
-- statement:
--   The Rg Exh Inj R construction uses the supp In sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/InjROfVanKG.lean#L20-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/InjROfVanKG.lean#L20-L24

import Mathlib
import Definitions.hex_cc.hex_c2.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_FarRegularity_LKTExists
import Definitions.hex_17.hex_e2.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_CreationOperators_FilterAll
import Definitions.hex_de.hex_c8.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_CreationOperators_KoszulDifferentialAnticommutator
import Definitions.hex_98.hex_2b.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_CreationOperators_WtProj
import Definitions.hex_d5.hex_b4.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_InjROfVanKG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgExhInjR
open CompanionTheory.D.LK CompanionTheory.D.LK.Car CompanionTheory.RgExh.U
open Formalism.REAL (GlRel KHighest IsWeight)
open CompanionTheory.D.DSIC (KRel KUnit)
open PI.UpqRep (rhoC)
variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.CompanionTheory.RgExhInjR.suppIn_sub {P : Pos n → Prop} {x y : Cn n V} (hx : SuppIn P x) (hy : SuppIn P y) : SuppIn P (x - y) := by sorry
