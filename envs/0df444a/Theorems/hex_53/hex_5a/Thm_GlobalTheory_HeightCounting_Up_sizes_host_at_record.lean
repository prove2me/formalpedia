-- Prove2me | Theorems.hex_53.hex_5a.Thm_GlobalTheory_HeightCounting_Up_sizes_host_at_record
-- name    : GlobalTheory.HeightCounting.Up.sizes_host_at_record
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T10:33:17.634365+00:00
-- url     : https://prove2.me/theorems/535ab123-a3b6-52db-b2a4-2f97c285eaea
-- title:
--   Up: sizes host at record
-- statement:
--   The Up construction uses the sizes host at record property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EventuallySizesCongruencesHostFactsColumnChoices.lean#L22-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EventuallySizesCongruencesHostFactsColumnChoices.lean#L22-L27

import Mathlib
import Definitions.hex_ea.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CenLocOfCenReal
import Definitions.hex_5e.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CoreEq
import Definitions.hex_86.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoFormsOff
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsRhoPtOfSplitting
import Definitions.hex_73.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsComp
import Definitions.hex_4a.hex_8c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DepthZeroWild_bcd00ddcccd6dbbf
import Definitions.hex_37.hex_38.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DepthZeroSupport_dfb73a3cc2ec71f1
import Definitions.hex_9d.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalGlobalAboveL
import Definitions.hex_18.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EventuallyHundredLeHermitianRankColumnChoicesStatement
import Definitions.hex_8f.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EventuallyTwoMulRankLeLevelPrimeStatement
import Definitions.hex_44.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EventuallyCoeffFieldContainsRootOfUnityGroupOrdeStatement
import Definitions.hex_ff.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EventuallyHostEqCompositumTotallyRealImagQuadratStatement
import Definitions.hex_97.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EventuallyBaseChangeHypothesesColumnChoicesStatement
import Definitions.hex_fd.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EventuallySpacesVDefiniteColumnChoicesStatement
import Definitions.hex_db.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EventuallyAuxiliaryPlacesSplitDistinctStatement
import Definitions.hex_bb.hex_69.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EventuallySizesCongruencesHostFactsColumnChoices
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_bb.hex_6d.Thm_GlobalTheory_Fc_Link_host

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.TypeRec.factG
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up

theorem GlobalTheory.HeightCounting.Up.sizes_host_at_record : EvLgG fun K B f _ => KPx B f → ∀ (T : TwDat B) (w : ColW B f T) (Z : w.Lt), 100 ≤ (w.D Z).R.r ∧ (∀ k, 2 * (w.D Z).R.r ≤ (w.D Z).host.g k) ∧ RootsLL (w.D Z) ∧ SphericalInertData.HypEFK (w.D Z) ∧ SphericalInertData.HypCM (w.D Z) ∧ (∀ j, 1 ≤ j → j ≤ (w.D Z).R.m → ((w.D Z).sp.V j).IsDefinite) ∧ ∃ w0, GlobalTheory.LamTie.PlacesOk (w.D Z).host (AbsolutelyIrreducibleSpan.q0 (w.D Z)) w0 := by sorry
