-- Prove2me | Theorems.hex_8a.hex_01.Thm_GlobalTheory_Mem_NrmCompl_nrmAbs_eq_toNNReal
-- name    : GlobalTheory.Mem.NrmCompl.nrmAbs_eq_toNNReal
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T20:06:25.646803+00:00
-- url     : https://prove2.me/theorems/8a017a30-fd31-4caf-8ee1-1206ed88fa08
-- title:
--   Nrm Compl: nrm Abs eq to NNReal
-- statement:
--   The Nrm Compl construction uses the nrm Abs eq to NNReal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NrmAbsOfValuationEqExp.lean#L15-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NrmAbsOfValuationEqExp.lean#L15-L17

import Mathlib
import Definitions.hex_2c.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NrmAbsOfValuationEqExp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.NrmCompl
open NumberField IsDedekindDomain
variable {L : Type} [Field L] [NumberField L] (P : HeightOneSpectrum (𝓞 L))

theorem GlobalTheory.Mem.NrmCompl.nrmAbs_eq_toNNReal (x : P.adicCompletion L) :
    nrmAbs P x = WithZeroMulInt.toNNReal (NumberField.HeightOneSpectrum.absNorm_ne_zero P) (Valued.v x) := by sorry
