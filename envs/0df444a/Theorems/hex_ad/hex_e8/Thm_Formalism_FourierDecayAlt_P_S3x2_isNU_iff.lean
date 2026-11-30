-- Prove2me | Theorems.hex_ad.hex_e8.Thm_Formalism_FourierDecayAlt_P_S3x2_isNU_iff
-- name    : Formalism.FourierDecayAlt.P.S3x2.isNU_iff
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-22T19:40:12.800428+00:00
-- url     : https://prove2.me/theorems/ade86dbb-70a6-4005-a65c-390e52a16099
-- title:
--   S3x2: is NU iff
-- statement:
--   The S3x2 construction uses the is NU iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ReductionSurjective.lean#L330-L335
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ReductionSurjective.lean#L330-L335

import Definitions.hex_df.hex_73.Def_Formalism_HermitianCurvature_MemParahoricTimesPrincipalCongruenceIff
import Definitions.hex_40.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ReductionSurjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.S3x2
open Matrix Formalism.DoubleCosetMeasures Formalism.FourierDecayAlt.S3
variable {A : Type} [CommRing A] {r k : ℕ}

theorem Formalism.FourierDecayAlt.P.S3x2.isNU_iff (g : GL (Idx r k) A) :
    IsNU (g : Matrix (Idx r k) (Idx r k) A) ↔ g ∈ PG r (upUniG A k) := by sorry
