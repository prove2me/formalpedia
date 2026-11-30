-- Prove2me | Theorems.hex_b3.hex_c5.Thm_Formalism_WachCohomologyFacts_PContractBij_pow_smul_top_anti
-- name    : Formalism.WachCohomologyFacts.PContractBij.pow_smul_top_anti
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:53:33.022626+00:00
-- url     : https://prove2.me/theorems/b3c5816e-cb3d-5056-a891-d9ffb4f2e03d
-- title:
--   PContract Bij: pow smul top anti
-- statement:
--   The PContract Bij construction uses the pow smul top anti property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/ContractBij.lean#L7-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/ContractBij.lean#L7-L9

import Definitions.hex_22.hex_df.Def_Formalism_FrobeniusContraction_Statement
import Definitions.hex_12.hex_cd.Def_Formalism_FrobeniusContraction_FrobeniusContractionProofs_ContractBij
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.WachCohomologyFacts Formalism.WachCohomologyFacts.PContractBij
variable {R P : Type} [CommRing R] [AddCommGroup P] [Module R P] (I : Ideal R)

theorem Formalism.WachCohomologyFacts.PContractBij.pow_smul_top_anti {m n : ℕ} (h : m ≤ n) :
    (I ^ n • ⊤ : Submodule R P) ≤ (I ^ m • ⊤ : Submodule R P) := by sorry
