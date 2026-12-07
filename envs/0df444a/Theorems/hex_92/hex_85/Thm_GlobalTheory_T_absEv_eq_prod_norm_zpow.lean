-- Prove2me | Theorems.hex_92.hex_85.Thm_GlobalTheory_T_absEv_eq_prod_norm_zpow
-- name    : GlobalTheory.T.absEv_eq_prod_norm_zpow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:20:11.122485+00:00
-- url     : https://prove2.me/theorems/928536a1-b530-5631-8769-5b2feec4b259
-- title:
--   T: abs Ev eq prod norm zpow
-- statement:
--   The T construction uses the abs Ev eq prod norm zpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbsEvEqProdNormZpowStatement.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbsEvEqProdNormZpowStatement.lean#L14-L15

import Mathlib
import Definitions.hex_c4.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsEvEqProdNormZpow
import Mathlib
import Definitions.hex_0d.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValAtOfUnder
import Definitions.hex_c9.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsEvEqProdNormZpowStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.UnrEuler
open GlobalTheory.Doubling (absE absEv unitFin ideleAt)
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.absEv_eq_prod_norm_zpow : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (v : Pl F) (x : (Fv F v ⊗[F] E)ˣ), ((absEv F E v x : ℝ≥0) : ℝ) = ∏ w ∈ Formalism.L2.Host.aboveF (L := E) F v, (Ideal.absNorm w.asIdeal : ℝ) ^ (-GlobalTheory.UnrTate.ordAt v w x) := by sorry
