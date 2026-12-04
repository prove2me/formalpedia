-- Prove2me | Theorems.hex_b8.hex_cf.Thm_GlobalTheory_Mem_not_exc_of_cong_sq
-- name    : GlobalTheory.Mem.not_exc_of_cong_sq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T20:07:52.199409+00:00
-- url     : https://prove2.me/theorems/b8cf9cd1-743c-5755-a6fd-19a6fe8d4894
-- title:
--   Mem: not exc of cong sq
-- statement:
--   The Mem construction uses the not exc of cong sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsModulusBbDisjoint.lean#L21-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsModulusBbDisjoint.lean#L21-L55

import Mathlib
import Definitions.hex_9e.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RootOfUnityEightQMemCoeffGaloisSubfield
import Definitions.hex_ce.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Spaces
import Definitions.hex_78.hex_6c.Def_Formalism_SharpRestriction_InertJacobiLevels_HostFam
import Definitions.hex_38.hex_66.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsModulusBbDisjoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.Mem

theorem GlobalTheory.Mem.not_exc_of_cong_sq {M l g e c k : ℕ} (hl : l.Prime) (hM : l ^ k ∣ M) (hM0 : 0 < M)
    (hg : g = 1 + 2 * M + M ^ 2 * c) (hbig : M ^ 8 ≤ g) (h1 : 1 ≤ e) (hk : 2 * e < l ^ k) :
    ¬ Formalism.CyclotomicNorms.Exc g e l := by sorry
