-- Prove2me | Theorems.hex_a7.hex_40.Thm_GlobalTheory_CompanionTheory_HCdecomp_adH_evd
-- name    : GlobalTheory.CompanionTheory.HCdecomp.adH_evd
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T07:23:26.433599+00:00
-- url     : https://prove2.me/theorems/a740a4e7-404d-4676-a4ff-aba1781e30d5
-- title:
--   HCdecomp: ad H evd
-- statement:
--   The HCdecomp construction uses the ad H evd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/InNOfMem.lean#L110-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/InNOfMem.lean#L110-L118

import Mathlib
import Definitions.hex_f7.hex_db.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_LowKMultOneP
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_2a.hex_4a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_InNOfMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HCdecomp
open Formalism.REAL (GlRel)
open CompanionTheory.D.LK
variable {n : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.CompanionTheory.HCdecomp.adH_evd {E : Fin n → Fin n → Module.End ℂ V} (hE : GlRel E) (b : FreeAlgebra ℂ (Fin n)) :
    adH E (evd (fun c => E c c) b) = 0 := by sorry
