-- Prove2me | Theorems.hex_55.hex_1e.Thm_P2M_GlobalTheory_VacKInf_LeviFix_compAt_mul__516887961c9b
-- name    : P2M_GlobalTheory_VacKInf_LeviFix_compAt_mul__516887961c9b
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T01:00:21.619052+00:00
-- url     : https://prove2.me/theorems/551e7345-dc7f-5b0f-bca1-ba8e11b5399b
-- title:
--   P2 M Global Theory Vac KInf Levi Fix comp At mul  516887961c9b: P2 M Global Theory Vac KInf Levi Fix comp At mul  516887961c9b
-- statement:
--   The P2 M Global Theory Vac KInf Levi Fix comp At mul  516887961c9b construction uses the P2 M Global Theory Vac KInf Levi Fix comp At mul  516887961c9b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaussMulUnitary.lean#L15-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaussMulUnitary.lean#L15-L17

import Mathlib
import Definitions.hex_97.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacOfMemFockA
import Definitions.hex_e1.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsTopologicalRingAE
import Definitions.hex_8c.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussMulUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal TensorProduct Classical
open MeasureTheory NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.Eis GlobalTheory.MixModel GlobalTheory.RegSW GlobalTheory.RegSch
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.VacKInf GlobalTheory.VacKInf.LeviFix
variable {D : D7}

theorem P2M_GlobalTheory_VacKInf_LeviFix_compAt_mul__516887961c9b (θ : InfFam D) (τ : D.what₂.Tau) {k m n : ℕ} (x : Mx D k m) (y : Mx D m n) :
    compAt θ τ (HMul.hMul x y : Mx D k n) = compAt θ τ x * compAt θ τ y := by sorry

alias «GlobalTheory».«VacKInf».«LeviFix».«compAt_mul'» := P2M_GlobalTheory_VacKInf_LeviFix_compAt_mul__516887961c9b
