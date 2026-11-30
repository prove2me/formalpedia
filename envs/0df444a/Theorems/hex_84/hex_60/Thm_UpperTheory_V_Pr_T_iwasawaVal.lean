-- Prove2me | Theorems.hex_84.hex_60.Thm_UpperTheory_V_Pr_T_iwasawaVal
-- name    : UpperTheory.V.Pr.T.iwasawaVal
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T02:29:04.218272+00:00
-- url     : https://prove2.me/theorems/8460c0d3-f21b-46ce-a208-6e823d8e65ce
-- title:
--   T: iwasawa Val
-- statement:
--   The T construction uses the iwasawa Val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CurveDVRSpecialization/SelfTwistEigenvalues/IwasawaVal.lean#L117-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CurveDVRSpecialization/SelfTwistEigenvalues/IwasawaVal.lean#L117-L125

import Mathlib
import Definitions.hex_30.hex_7d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_SelfTwistEigenvalues_IwasawaVal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Matrix

theorem UpperTheory.V.Pr.T.iwasawaVal :
    ∀ {K : Type} [Field K] (V : ValuationSubring K) (n : ℕ) (Y : Matrix (Fin n) (Fin n) K),
      ∃ k : GL (Fin n) V, (((k : Matrix (Fin n) (Fin n) V).map V.subtype) * Y).BlockTriangular id := by sorry
