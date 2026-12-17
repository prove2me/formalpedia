-- Prove2me | Theorems.hex_b9.hex_81.Thm_GlobalTheory_BlowQF_rho_over
-- name    : GlobalTheory.BlowQF.rho_over
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T00:29:51.763627+00:00
-- url     : https://prove2.me/theorems/b9815993-4936-5f9c-aa3b-ce126cec1fc3
-- title:
--   Blow QF: rho over
-- statement:
--   The Blow QF construction uses the rho over property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PullbackDivisorAmpleMapSupport.lean#L18-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PullbackDivisorAmpleMapSupport.lean#L18-L38

import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_88.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormalizedBlowupSeparated
import Definitions.hex_c9.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetOmIsLBOfAmple
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_de.hex_90.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteFiberAmpleTorsionStatement
import Definitions.hex_c5.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetBundleTrivialOnFibersStatement
import Definitions.hex_dc.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlowupDivisorTrivialOnFibersStatement
import Definitions.hex_11.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PullbackDivisorAmpleMapSupport
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_76.hex_d9.Thm_GlobalTheory_ShFam_FinalTheorems_gen
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_a3.hex_17.Thm_GlobalTheory_ZH_FibTorus_gen
import Theorems.hex_f8.hex_0e.Thm_GlobalTheory_ZJ_TestNorm_IsLift_gen
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
open GlobalTheory GlobalTheory.BlowQF

theorem GlobalTheory.BlowQF.rho_over : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l)
    (c : Coeff l) (X : GMod Xo c) (Y : Model Xo c (RingHom.id c.F)) (ρ : gen Y ⟶ gen X),
    Y.jQ ≫ ρ = X.jQ → ρ ≫ genStr X = genStr Y := by sorry
