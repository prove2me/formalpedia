-- Prove2me | Theorems.hex_9a.hex_0b.Thm_GlobalTheory_ThK_LeviSmall_resEtaPow_div
-- name    : GlobalTheory.ThK.LeviSmall.resEtaPow_div
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T02:26:59.086748+00:00
-- url     : https://prove2.me/theorems/9a0b5365-f939-50fa-800b-202618ecd723
-- title:
--   Levi Small: res Eta Pow div
-- statement:
--   The Levi Small construction uses the res Eta Pow div property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAEigenThetaTorus.lean#L18-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAEigenThetaTorus.lean#L18-L26

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_1a.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneSecondVariableStatement
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEq
import Definitions.hex_d9.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAEigenThetaTorus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.LeviSmall
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.ThK.LeviSmall.resEtaPow_div {K : Subgroup (AF F)ˣ} {α β : Chr F E} {n m : ℕ} (hα : ResEtaPow K α n) (hβ : ResEtaPow K β m) :
    ResEtaPow K (α / β) (m + n) := by sorry
