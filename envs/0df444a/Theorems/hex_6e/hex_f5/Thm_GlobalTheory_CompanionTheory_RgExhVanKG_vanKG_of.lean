-- Prove2me | Theorems.hex_6e.hex_f5.Thm_GlobalTheory_CompanionTheory_RgExhVanKG_vanKG_of
-- name    : GlobalTheory.CompanionTheory.RgExhVanKG.vanKG_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-30T15:53:53.788651+00:00
-- url     : https://prove2.me/theorems/6ef550d3-4dc4-5598-9269-ddda3e6d67d3
-- title:
--   Rg Exh Van KG: van KG of
-- statement:
--   The Rg Exh Van KG construction uses the van KG of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/VanKGOf.lean#L17-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/VanKGOf.lean#L17-L84

import Definitions.hex_cc.hex_c2.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_FarRegularity_LKTExists
import Definitions.hex_20.hex_1f.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_LowKTypeMultiplicityOneUnconditional
import Definitions.hex_45.hex_6a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_VanKGOf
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgExhVanKG
open CompanionTheory.D.LK
open CompanionTheory.D.LK.Car
open CompanionTheory.RgExh.U
open Formalism.REAL (GlRel KHighest IsWeight CasK)
open PI.UpqRep (rhoC nsq)
open CompanionTheory.D.DSIC (KRel KUnit KStab)

theorem GlobalTheory.CompanionTheory.RgExhVanKG.vanKG_of (hN : NumKG) : VanKG := by sorry
