-- Prove2me | Theorems.hex_ba.hex_82.Thm_GlobalTheory_LiftWeightForced_wd_lam_lo
-- name    : GlobalTheory.LiftWeightForced.wd_lam_lo
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T10:12:40.255329+00:00
-- url     : https://prove2.me/theorems/ba82fb8a-15eb-5568-b796-9f8ea8de9673
-- title:
--   Lift Weight Forced: wd lam lo
-- statement:
--   The Lift Weight Forced construction uses the wd lam lo property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LambdaPrimeAllPoints.lean#L46-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LambdaPrimeAllPoints.lean#L46-L51

import Mathlib
import Definitions.hex_f3.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AtPtsImp
import Definitions.hex_9d.hex_05.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LamGeoEqFormula
import Definitions.hex_39.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LambdaPrimeAllPoints
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_30.hex_e9.Thm_Formalism_FourierDecayAlt_P_NFRadRedS_wd
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Pj Formalism.IndefR Formalism.IndefR.Links GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.ExpTie
open GlobalTheory GlobalTheory.LiftWeightForced
open Formalism.IndefR.IndefiniteWeightData
variable (D : D7) (j : Fin D.R.m) (τ : D.what₂.Tau)

theorem GlobalTheory.LiftWeightForced.wd_lam_lo (i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ D.R.k - 1) :
    ((wd D j τ).lam i : ℚ) = (D.hc τ).v ⟨i - 1, by omega⟩ := by sorry
