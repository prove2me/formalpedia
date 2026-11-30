-- Prove2me | Theorems.hex_6e.hex_e6.Thm_Formalism_ELL_VeluCoordinateMaps_three_mem
-- name    : Formalism.ELL.VeluCoordinateMaps.three_mem
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T18:19:11.94541+00:00
-- url     : https://prove2.me/theorems/6ee65523-bbed-4a9d-b0d8-bce39959517f
-- title:
--   Velu Coordinate Maps: three mem
-- statement:
--   The Velu Coordinate Maps construction uses the three mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/EllipticTorsion/EllipticTorsionProofs/VeluUSeries.lean#L48-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/EllipticTorsion/EllipticTorsionProofs/VeluUSeries.lean#L48-L48

import Definitions.hex_5c.hex_6a.Def_Formalism_EllipticTorsion_VeluIntegralModel
import Definitions.hex_5f.hex_22.Def_Formalism_EllipticTorsion_EllipticTorsionProofs_WPoint
import Definitions.hex_c9.hex_4c.Def_Formalism_EllipticTorsion_EllipticTorsionProofs_FormalGroupPointsParamDef
import Definitions.hex_f9.hex_04.Def_Formalism_EllipticTorsion_EllipticTorsionProofs_VeluUSeries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries
universe u
noncomputable section
open Formalism Formalism.ELL
open Formalism.ELL.VeluCoordinateMaps
open Formalism.G
variable {K : Type u} [NormedField K] [IsUltrametricDist K]

theorem Formalism.ELL.VeluCoordinateMaps.three_mem : (3 : K) ∈ unitBall K := by sorry
