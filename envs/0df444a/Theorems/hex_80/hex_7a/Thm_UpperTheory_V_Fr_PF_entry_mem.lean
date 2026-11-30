-- Prove2me | Theorems.hex_80.hex_7a.Thm_UpperTheory_V_Fr_PF_entry_mem
-- name    : UpperTheory.V.Fr.PF.entry_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:19:31.717291+00:00
-- url     : https://prove2.me/theorems/807a0ddb-6cfe-517b-9f5d-cdd34340671a
-- title:
--   PF: entry mem
-- statement:
--   The PF construction uses the entry mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/FrobeniusSmoothVectors/EntryMod.lean#L21-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/FrobeniusSmoothVectors/EntryMod.lean#L21-L27

import Definitions.hex_37.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ResMapBijective
import Definitions.hex_6c.hex_7e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_EntryMod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Alg
open UpperTheory UpperTheory.V UpperTheory.V.Fr UpperTheory.V.Fr.PF
variable {G C K : Type} [Monoid G] [CommRing C] [CommRing K] [Algebra C K] {n : ℕ}
  (r : G →* Matrix (Fin n) (Fin n) K)

theorem UpperTheory.V.Fr.PF.entry_mem {a : Matrix (Fin n) (Fin n) K} (ha : a ∈ Submodule.span C (Set.range r)) (i j : Fin n) :
    a i j ∈ Submodule.span C (Set.range fun g => r g i j) := by sorry
