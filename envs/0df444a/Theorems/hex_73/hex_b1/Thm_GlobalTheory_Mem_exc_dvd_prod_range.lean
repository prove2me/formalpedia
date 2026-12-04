-- Prove2me | Theorems.hex_73.hex_b1.Thm_GlobalTheory_Mem_exc_dvd_prod_range
-- name    : GlobalTheory.Mem.exc_dvd_prod_range
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T20:07:05.995008+00:00
-- url     : https://prove2.me/theorems/73b12932-7c94-5063-b46b-d6b4989152d8
-- title:
--   Mem: exc dvd prod range
-- statement:
--   The Mem construction uses the exc dvd prod range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsModulusBbDisjoint.lean#L8-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsModulusBbDisjoint.lean#L8-L19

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

theorem GlobalTheory.Mem.exc_dvd_prod_range {g e l r : ℕ} (hg : 1 ≤ g) (h1 : 1 ≤ e) (hr : e ≤ r) (h : Formalism.CyclotomicNorms.Exc g e l) :
    l ∣ ∏ i ∈ Finset.range r, (g ^ (i + 1) - 1) := by sorry
