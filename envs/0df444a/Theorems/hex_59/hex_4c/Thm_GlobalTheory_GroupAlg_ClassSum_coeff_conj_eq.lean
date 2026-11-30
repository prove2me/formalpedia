-- Prove2me | Theorems.hex_59.hex_4c.Thm_GlobalTheory_GroupAlg_ClassSum_coeff_conj_eq
-- name    : GlobalTheory.GroupAlg.ClassSum.coeff_conj_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:52:46.517805+00:00
-- url     : https://prove2.me/theorems/594cef80-a239-4581-9b46-296d9fe08afc
-- title:
--   Class Sum: coeff conj eq
-- statement:
--   The Class Sum construction uses the coeff conj eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CenterMonoidAlgebraLeSpanCentralIntegral.lean#L32-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CenterMonoidAlgebraLeSpanCentralIntegral.lean#L32-L39

import Mathlib
import Definitions.hex_7c.hex_80.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CenterMonoidAlgebraLeSpanCentralIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.GroupAlg GlobalTheory.GroupAlg.ClassSum
open MonoidAlgebra
variable {G : Type} [Group G] [Fintype G]

theorem GlobalTheory.GroupAlg.ClassSum.coeff_conj_eq {R : Type} [CommRing R] (z : MonoidAlgebra R G)
    (hz : z ∈ Subalgebra.center R (MonoidAlgebra R G)) {a b : G} (hab : IsConj a b) :
    z.coeff a = z.coeff b := by sorry
