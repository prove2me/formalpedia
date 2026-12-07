-- Prove2me | Theorems.hex_53.hex_13.Thm_GlobalTheory_SWLinkChart_mem_iff
-- name    : GlobalTheory.SWLinkChart.mem_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:18:37.203573+00:00
-- url     : https://prove2.me/theorems/53130a96-174f-53a0-9085-67861f27e6a3
-- title:
--   SWLink Chart: mem iff
-- statement:
--   The SWLink Chart construction uses the mem iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WittChangeBasisUnitaryIso.lean#L72-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WittChangeBasisUnitaryIso.lean#L72-L76

import Mathlib
import Definitions.hex_a5.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockMatrixTwoByTwoFinTranspose
import Definitions.hex_34.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittChangeBasisUnitaryIso
import Theorems.hex_7e.hex_4c.Thm_GlobalTheory_IdemPrime_mem_iff
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_54.hex_c8.Thm_GlobalTheory_SplitDualLat_mem_iff
import Theorems.hex_ec.hex_22.Thm_GlobalTheory_UnitarySplit_mem_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Doubling GlobalTheory.MixModel GlobalTheory.SWLit
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (UA incM ratU)
open GlobalTheory.WeilM (Darboux symp schA thetaSum UG)
open GlobalTheory.SiegelFormula (coord)
open scoped GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SWLink
open GlobalTheory GlobalTheory.SWLinkChart

theorem GlobalTheory.SWLinkChart.mem_iff {D : D7} {k : ℕ} (J W : Matrix (Fin k) (Fin k) D.host.E) (t : GL (Fin k) (AE D))
    (hG : (t.1 : Mx D k k)ᵀ * rat J * cj t.1 = rat W) (hW : cj (rat W : Mx D k k) = rat W) (g : GL (Fin k) (AE D)) :
    g ∈ UG (cAl D) (incM D.host.F J) ↔ t⁻¹ * g * t ∈ HR (AF D.host.F) D.sp.cm.sig W := by sorry
