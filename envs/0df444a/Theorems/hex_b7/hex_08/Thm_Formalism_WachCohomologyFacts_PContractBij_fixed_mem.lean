-- Prove2me | Theorems.hex_b7.hex_08.Thm_Formalism_WachCohomologyFacts_PContractBij_fixed_mem
-- name    : Formalism.WachCohomologyFacts.PContractBij.fixed_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:54:37.175377+00:00
-- url     : https://prove2.me/theorems/b708c086-f224-4b16-99e8-7ab26f1586bd
-- title:
--   PContract Bij: fixed mem
-- statement:
--   The PContract Bij construction uses the fixed mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/ContractBij.lean#L21-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/ContractBij.lean#L21-L27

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
variable {I}

theorem Formalism.WachCohomologyFacts.PContractBij.fixed_mem (f : P →+ P)
    (hf : ∀ k : ℕ, ∀ x ∈ (I ^ k • ⊤ : Submodule R P), f x ∈ (I ^ (k + 1) • ⊤ : Submodule R P))
    (d : P) (hd : f d = d) : ∀ k : ℕ, d ∈ (I ^ k • ⊤ : Submodule R P)
  := by sorry
