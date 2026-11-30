-- Prove2me | Theorems.hex_c3.hex_61.Thm_GlobalTheory_CompanionTheory_RgExhInjR_suppIn_bd
-- name    : GlobalTheory.CompanionTheory.RgExhInjR.suppIn_bd
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-30T15:53:49.124949+00:00
-- url     : https://prove2.me/theorems/c3617135-1133-5582-9f08-b3bcd84e159e
-- title:
--   Rg Exh Inj R: supp In bd
-- statement:
--   The Rg Exh Inj R construction uses the supp In bd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/InjROfVanKG.lean#L33-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/InjROfVanKG.lean#L33-L44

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

theorem GlobalTheory.CompanionTheory.RgExhInjR.suppIn_bd {P : Pos n → Prop}
    (hP : ∀ i j k : Pos n, i.1.2 = j.1.1 → k.1.1 = i.1.1 → k.1.2 = j.1.2 → P i → P j → P k)
    (E : Fin n → Fin n → Module.End ℂ V) {x : Cn n V} (hx : SuppIn P x) : SuppIn P (bd (allT n) E x) := by sorry
