-- Prove2me | Theorems.hex_93.hex_8d.Thm_Formalism_ELL_CubeTwoAlt_Fp_diag
-- name    : Formalism.ELL.CubeTwoAlt.Fp_diag
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T18:09:25.869214+00:00
-- url     : https://prove2.me/theorems/938dd05f-30e0-4ed2-a216-c9da944ced63
-- title:
--   Cube Two Alt: Fp diag
-- statement:
--   The Cube Two Alt construction uses the Fp diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/EllipticTorsion/EllipticTorsionProofs/CubeTwo.lean#L222-L251
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/EllipticTorsion/EllipticTorsionProofs/CubeTwo.lean#L222-L251

import Definitions.hex_c3.hex_cd.Def_Formalism_EllipticTorsion_CoeffRing
import Definitions.hex_eb.hex_c2.Def_Formalism_EllipticTorsion_EllipticTorsionProofs_WChord
import Definitions.hex_95.hex_41.Def_Formalism_EllipticTorsion_EllipticTorsionProofs_ExistsUnitFactor
import Definitions.hex_9d.hex_27.Def_Formalism_EllipticTorsion_EllipticTorsionProofs_WSubst
import Definitions.hex_c6.hex_d5.Def_Formalism_EllipticTorsion_EllipticTorsionProofs_WSeries
import Definitions.hex_5f.hex_22.Def_Formalism_EllipticTorsion_EllipticTorsionProofs_WPoint
import Definitions.hex_fb.hex_92.Def_Formalism_EllipticTorsion_EllipticTorsionProofs_FormalGroupPointsHomDef
import Definitions.hex_e6.hex_64.Def_Formalism_EllipticTorsion_EllipticTorsionProofs_JetsTwo
import Definitions.hex_92.hex_86.Def_Formalism_EllipticTorsion_EllipticTorsionProofs_CubeTwo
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
open Formalism.ELL.CubeTwoAlt
open WeierstrassChordSeries
variable {K : Type u} [Field K]
local notation "cc" => MvPowerSeries.constantCoeff
variable {W : WeierstrassCurve K} {w : PowerSeries K}

theorem Formalism.ELL.CubeTwoAlt.Fp_diag (hw : WFixed W w) :
    ((WeierstrassChordSeries.F2 W w).subst ![(MvPowerSeries.X 0 : MvPowerSeries (Fin 2) K),
      (invSer W w).subst (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) K)]).subst
        ![(MvPowerSeries.X 0 : MvPowerSeries (Fin 2) K), MvPowerSeries.X 0] = 0 := by sorry
