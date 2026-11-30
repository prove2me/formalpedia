-- Prove2me | Theorems.hex_c3.hex_8c.Thm_Formalism_FourierDecayAlt_P_S3x2_red_surjective
-- name    : Formalism.FourierDecayAlt.P.S3x2.red_surjective
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-22T19:24:07.221297+00:00
-- url     : https://prove2.me/theorems/c38c1e72-d394-42f2-9ecd-f956d1fab988
-- title:
--   S3x2: red surjective
-- statement:
--   The S3x2 construction uses the red surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ReductionSurjective.lean#L360-L373
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ReductionSurjective.lean#L360-L373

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
variable (o : Type) [CommRing o] [IsLocalRing o]
local notation "𝔽" => IsLocalRing.ResidueField o

theorem Formalism.FourierDecayAlt.P.S3x2.red_surjective (ι : Type) [Fintype ι] [DecidableEq ι] : Function.Surjective (red o ι) := by sorry
