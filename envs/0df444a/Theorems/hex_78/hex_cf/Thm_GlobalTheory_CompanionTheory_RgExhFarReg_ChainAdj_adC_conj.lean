-- Prove2me | Theorems.hex_78.hex_cf.Thm_GlobalTheory_CompanionTheory_RgExhFarReg_ChainAdj_adC_conj
-- name    : GlobalTheory.CompanionTheory.RgExhFarReg.ChainAdj.adC_conj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-30T15:54:42.925744+00:00
-- url     : https://prove2.me/theorems/78cf6a71-1532-5f6b-a3fe-e33373f50868
-- title:
--   Chain Adj: ad C conj
-- statement:
--   The Chain Adj construction uses the ad C conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/LeviActionUnitaryAdjoint.lean#L91-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/LeviActionUnitaryAdjoint.lean#L91-L93

import Mathlib
import Definitions.hex_cc.hex_c2.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_FarRegularity_LKTExists
import Definitions.hex_1a.hex_f8.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_CreationOperators_DifferentialBoundedSupport
import Definitions.hex_1c.hex_bb.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LeviActionUnitaryAdjoint
import Theorems.hex_41.hex_db.Thm_CompanionTheory_D_LK_Car_ann_apply
import Theorems.hex_36.hex_90.Thm_CompanionTheory_D_LK_Car_cre_apply
import Theorems.hex_83.hex_e7.Thm_CompanionTheory_D_LK_Car_sg_erase
import Theorems.hex_2b.hex_2e.Thm_CompanionTheory_D_LK_Car_tw_self

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset CompanionTheory.RgExh CompanionTheory.RgExh.U
open CompanionTheory.D.LK (Pos Cn ann cre lift bd om cpt allT LocFin sg)
open CompanionTheory.D.LK.Car (ann_apply cre_apply sg_erase tw_self)
open Formalism.REAL (GlRel KHighest IsWeight)
open CompanionTheory.D.DSIC (KUnit)
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgExhFarReg GlobalTheory.CompanionTheory.RgExhFarReg.ChainAdj
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

theorem GlobalTheory.CompanionTheory.RgExhFarReg.ChainAdj.adC_conj (p q : Fin n) (i k : Pos n) : (starRingEnd ℂ) (adC p q i k) = adC p q i k := by sorry
