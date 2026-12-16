-- Prove2me | Theorems.hex_4e.hex_ff.Thm_GlobalTheory_FlagEmb_PlkSpan_plk_comb
-- name    : GlobalTheory.FlagEmb.PlkSpan.plk_comb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T20:42:11.999219+00:00
-- url     : https://prove2.me/theorems/4effe215-6b10-5381-b4af-18193a96b233
-- title:
--   Plk Span: plk comb
-- statement:
--   The Plk Span construction uses the plk comb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PluckerNonzeroIffIndependent.lean#L52-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PluckerNonzeroIffIndependent.lean#L52-L59

import Mathlib
import Definitions.hex_44.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompGvec
import Definitions.hex_5e.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CauchyBinetPluckerAndCellCoordinates
import Definitions.hex_9f.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemSpanOfPluckerProportional
import Definitions.hex_ae.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLeftInverseOfFibrewiseInjective
import Definitions.hex_07.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PluckerNonzeroIffIndependent
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory GlobalTheory.LocM GlobalTheory.LieMet GlobalTheory.DRFlag GlobalTheory.GrCl
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.FlagMod (ev tanPull initSpan)
open GlobalTheory.FlagEmb (plN plk lform LeftInv)
open GlobalTheory.ProjSpace (pt)
noncomputable section
open GlobalTheory GlobalTheory.FlagEmb GlobalTheory.FlagEmb.PlkSpan

theorem GlobalTheory.FlagEmb.PlkSpan.plk_comb (K : Type) [Field K] (N k : ℕ) (u : Fin k → Fin (N + 1) → K) (T : Matrix (Fin k) (Fin k) K) :
    plk (fun l => ∑ j, T l j • u j) id = T.det • plk u id := by sorry
