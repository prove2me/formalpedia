-- Prove2me | Theorems.hex_8d.hex_08.Thm_GroundTheory_Automorphic_UnitaryAdmissible_ringEquiv_posIdele
-- name    : GroundTheory.Automorphic.UnitaryAdmissible.ringEquiv_posIdele
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T09:29:51.316065+00:00
-- url     : https://prove2.me/theorems/8d084ee4-eaeb-524d-a782-e908aed40bb8
-- title:
--   Unitary Admissible: ring Equiv pos Idele
-- statement:
--   The Unitary Admissible construction uses the ring Equiv pos Idele property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/UnitaryAdmissible/CuspCentral.lean#L18-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/UnitaryAdmissible/CuspCentral.lean#L18-L34

import Mathlib
import Definitions.hex_70.hex_2a.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsAreCuspForms
import Definitions.hex_2e.hex_b6.Def_GroundTheory_AutomorphicForms_DixmierMalliavinBasic
import Definitions.hex_7b.hex_9a.Def_GroundTheory_AutomorphicForms_UnitaryAdmissible_CuspCentral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.UnitaryAdmissible
open NumberField NumberField.InfinitePlace AutomorphicForm CuspidalSpectrum Reduction
open scoped NumberField.AdeleRing
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem GroundTheory.Automorphic.UnitaryAdmissible.ringEquiv_posIdele (r : ℝ) (hr : 0 < r) :
    InfiniteAdeleRing.ringEquiv_mixedSpace K ((posIdele (K := K) r hr : 𝔸[K]).1) =
      algebraMap ℝ (mixedEmbedding.mixedSpace K) r := by sorry
