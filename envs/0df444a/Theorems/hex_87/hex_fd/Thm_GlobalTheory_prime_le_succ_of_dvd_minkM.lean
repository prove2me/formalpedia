-- Prove2me | Theorems.hex_87.hex_fd.Thm_GlobalTheory_prime_le_succ_of_dvd_minkM
-- name    : GlobalTheory.prime_le_succ_of_dvd_minkM
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:37:24.512532+00:00
-- url     : https://prove2.me/theorems/87fd4eca-6449-5af9-8bef-574ddc496ea7
-- title:
--   Global Theory: prime le succ of dvd mink M
-- statement:
--   The Global Theory construction uses the prime le succ of dvd mink M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PrimeLeSuccOfDvdMinkM.lean#L10-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PrimeLeSuccOfDvdMinkM.lean#L10-L16

import Mathlib
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_d9.hex_08.Def_Formalism_LocalRingCardinality_DataMink
import Definitions.hex_7a.hex_4a.Def_Formalism_LocalRingCardinality_DataErr
import Definitions.hex_9b.hex_3e.Def_Formalism_LocalToGlobal_GlobalTheory_IsResidueClassZero
import Definitions.hex_a3.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PrimeLeSuccOfDvdMinkM
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions
open GlobalTheory

theorem GlobalTheory.prime_le_succ_of_dvd_minkM : ∀ n p : ℕ, p.Prime → p ∣ minkM n → p ≤ n + 1 := by sorry
