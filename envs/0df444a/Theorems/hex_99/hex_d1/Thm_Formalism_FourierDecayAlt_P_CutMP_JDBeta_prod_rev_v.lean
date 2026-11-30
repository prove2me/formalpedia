-- Prove2me | Theorems.hex_99.hex_d1.Thm_Formalism_FourierDecayAlt_P_CutMP_JDBeta_prod_rev_v
-- name    : Formalism.FourierDecayAlt.P.CutMP.JDBeta.prod_rev_v
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T10:58:03.605598+00:00
-- url     : https://prove2.me/theorems/99d12016-9051-5af5-ba7c-21778c5f3387
-- title:
--   JDBeta: prod rev v
-- statement:
--   The JDBeta construction uses the prod rev v property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDCapRGrpPBeta.lean#L208-L223
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDCapRGrpPBeta.lean#L208-L223

import Definitions.hex_02.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpPRad
import Definitions.hex_82.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpPBeta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JDBeta
open Formalism.FourierDecayAlt.P.CutMP Matrix
noncomputable section
variable {k r : ℕ}
variable (z : Fin (2 * r + k + 1) → ℂ) (x : Q.Mx k r) (v : Fin r → ℂ)
  (h1 : ∀ a : Fin r, ginvH k r x *ᵥ bvec (eI k r a) = v a • bvec (esI k r a))
  (h2 : ∀ p : Fin (2 * r + k + 1), p.val < r → (ginvH k r x *ᵥ z) p = 0)
omit h1

theorem Formalism.FourierDecayAlt.P.CutMP.JDBeta.prod_rev_v : (∏ i : Fin (2 * r + k + 1), (if h : i.val < r then v ⟨r - 1 - i.val, by omega⟩ else 1)) =
    ∏ a, v a := by sorry
