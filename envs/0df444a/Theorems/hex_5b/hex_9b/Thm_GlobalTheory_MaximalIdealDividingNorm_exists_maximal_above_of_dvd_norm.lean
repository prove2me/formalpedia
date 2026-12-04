-- Prove2me | Theorems.hex_5b.hex_9b.Thm_GlobalTheory_MaximalIdealDividingNorm_exists_maximal_above_of_dvd_norm
-- name    : GlobalTheory.MaximalIdealDividingNorm.exists_maximal_above_of_dvd_norm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T13:47:29.222597+00:00
-- url     : https://prove2.me/theorems/5b9b58e5-c6bf-50d9-9e52-c45e28a20151
-- title:
--   Maximal Ideal Dividing Norm: exists maximal above of dvd norm
-- statement:
--   The Maximal Ideal Dividing Norm construction uses the exists maximal above of dvd norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMaximalAboveOfDvdNormHost.lean#L10-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMaximalAboveOfDvdNormHost.lean#L10-L19

import Mathlib
import Definitions.hex_2a.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLocalComponentUnitaryMatrix
import Definitions.hex_6d.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryHeckeCharacterValues
import Definitions.hex_3f.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetVecEq
import Definitions.hex_c0.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMaximalAboveOfDvdNormHost
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.MaximalIdealDividingNorm

theorem GlobalTheory.MaximalIdealDividingNorm.exists_maximal_above_of_dvd_norm {K : Type*} [Field K] [NumberField K]
    (𝔪 : Ideal (𝓞 K)) {p : ℕ} (hp : p.Prime) (hd : p ∣ Ideal.absNorm 𝔪) :
    ∃ P : Ideal (𝓞 K), P.IsMaximal ∧ 𝔪 ≤ P ∧ (p : 𝓞 K) ∈ P := by sorry
