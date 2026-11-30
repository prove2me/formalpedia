-- Prove2me | Theorems.hex_da.hex_a4.Thm_GlobalTheory_NormFin_iotaL_apply
-- name    : GlobalTheory.NormFin.iotaL_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:55:57.087861+00:00
-- url     : https://prove2.me/theorems/daa40989-ddb5-57f0-ac56-2643027b6d09
-- title:
--   Norm Fin: iota L apply
-- statement:
--   The Norm Fin construction uses the iota L apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdempotentAdelicNormEqOfLocalNormEq.lean#L38-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdempotentAdelicNormEqOfLocalNormEq.lean#L38-L39

import Mathlib
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_88.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentAdelicNormEqOfLocalNormEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published
open GlobalTheory.Published.StrongApprox
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.NormFin
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.NormFin.iotaL_apply (v : HeightOneSpectrum (𝓞 F)) (a : Fv F v) :
    iotaL v a = pairA F 0 (singleV F v a) := by sorry
