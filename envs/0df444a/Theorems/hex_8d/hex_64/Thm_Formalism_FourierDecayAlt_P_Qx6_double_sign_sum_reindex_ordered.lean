-- Prove2me | Theorems.hex_8d.hex_64.Thm_Formalism_FourierDecayAlt_P_Qx6_double_sign_sum_reindex_ordered
-- name    : Formalism.FourierDecayAlt.P.Qx6.double_sign_sum_reindex_ordered
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T16:58:00.960453+00:00
-- url     : https://prove2.me/theorems/8d64d86a-35d6-5c3d-a03a-824eb9165af3
-- title:
--   Qx6: double sign sum reindex ordered
-- statement:
--   The Qx6 construction uses the double sign sum reindex ordered property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/QxChain.lean#L1910-L1951
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/QxChain.lean#L1910-L1951

import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx6
open Formalism.FourierDecayAlt.Q

theorem Formalism.FourierDecayAlt.P.Qx6.double_sign_sum_reindex_ordered {R M : Type*} [CommRing R] [AddCommGroup M] {m : ℕ} (β β' a a' : Fin m → R)
    (Λ : Fin m → Fin m → Fin m → Fin m → R →+ M) :
    (∑ w, ∑ w', ∑ x, ∑ x', if w ≠ w' ∧ x ≠ x' then Λ (min w w') (max w w') (min x x') (max x x')
        (((sg2 w w' * sg2 x x' : ℤ) : R) * (β w * β' w' * (a x * a' x'))) else 0) =
      ∑ i, ∑ i', ∑ j, ∑ j', if i < i' ∧ j < j' then Λ i i' j j'
        ((-1) ^ (i.val + i'.val + j.val + j'.val) * (β i * β' i' - β i' * β' i) * (a j * a' j' - a j' * a' j))
        else 0 := by sorry
