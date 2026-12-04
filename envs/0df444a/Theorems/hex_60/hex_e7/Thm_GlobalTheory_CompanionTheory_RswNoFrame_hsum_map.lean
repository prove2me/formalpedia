-- Prove2me | Theorems.hex_60.hex_e7.Thm_GlobalTheory_CompanionTheory_RswNoFrame_hsum_map
-- name    : GlobalTheory.CompanionTheory.RswNoFrame.hsum_map
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T16:31:46.696157+00:00
-- url     : https://prove2.me/theorems/60e75c7e-2fae-54ee-a593-6a5168109737
-- title:
--   Rsw No Frame: hsum map
-- statement:
--   The Rsw No Frame construction uses the hsum map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CongrOverOfFrame.lean#L380-L382
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CongrOverOfFrame.lean#L380-L382

import Mathlib
import Definitions.hex_cf.hex_a4.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_WeakApproximationFinitePlace
import Definitions.hex_56.hex_ec.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_HermitianHassePrincipleHolds
import Definitions.hex_6f.hex_56.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_ExistsGlIsometryCompEqOfNondegenerate
import Definitions.hex_d4.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CongrOverOfFrame
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix TensorProduct
open Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RswNoFrame
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum GlobalTheory.AdelicU GlobalTheory.MixModel
open PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L IsDedekindDomain NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem GlobalTheory.CompanionTheory.RswNoFrame.hsum_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {r : ℕ} (t : ℕ)
    (b : Matrix (Fin r) (Fin r) R) : (hsum t b).map f = hsum t (b.map f) := by sorry
