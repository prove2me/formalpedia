-- Prove2me | Theorems.hex_9b.hex_ff.Thm_Formalism_ELL_VeluCoordinateMaps_v_mem
-- name    : Formalism.ELL.VeluCoordinateMaps.v_mem
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T18:18:57.421748+00:00
-- url     : https://prove2.me/theorems/9bffb54c-bfa8-4d0a-b046-75ebc088e334
-- title:
--   Velu Coordinate Maps: v mem
-- statement:
--   The Velu Coordinate Maps construction uses the v mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/EllipticTorsion/EllipticTorsionProofs/VeluUSeries.lean#L64-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/EllipticTorsion/EllipticTorsionProofs/VeluUSeries.lean#L64-L68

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
variable {W : WeierstrassCurve K} (hW : IntegralModel W) {a b : K} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
include hW ha hb

theorem Formalism.ELL.VeluCoordinateMaps.v_mem : veluV W a b ∈ unitBall K := by sorry
