-- Prove2me | Theorems.hex_92.hex_c3.Thm_GlobalTheory_PsCo_PcEF_VandermondeCompactNoncompactSplit_sign_eq
-- name    : GlobalTheory.PsCo.PcEF.VandermondeCompactNoncompactSplit.sign_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T06:41:55.497045+00:00
-- url     : https://prove2.me/theorems/92c32f68-a205-5a1f-baed-6e285b6f9a38
-- title:
--   Vandermonde Compact Noncompact Split: sign eq
-- statement:
--   The Vandermonde Compact Noncompact Split construction uses the sign eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VandermondeSplitsCompactNoncompact.lean#L35-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VandermondeSplitsCompactNoncompact.lean#L35-L39

import Definitions.hex_63.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumEquiv
import Definitions.hex_2c.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_VdmSplit
import Definitions.hex_1e.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VandermondeSplitsCompactNoncompact
import Theorems.hex_19.hex_35.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_sign_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PsCo.PcEG
open Finset
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.PcEF GlobalTheory.PsCo.PcEF.VandermondeCompactNoncompactSplit
variable {n : ℕ}

theorem GlobalTheory.PsCo.PcEF.VandermondeCompactNoncompactSplit.sign_eq (ε : Fin n → Bool) :
    (∏ x : Fin n × Fin n, if ε x.1 = true ∧ ε x.2 = false ∧ x.2 < x.1 then (-1 : ℂ) else 1) =
      (-1) ^ ReciprocityTheory.ChartRestriction.DS.TRGap.sDeg ε := by sorry
