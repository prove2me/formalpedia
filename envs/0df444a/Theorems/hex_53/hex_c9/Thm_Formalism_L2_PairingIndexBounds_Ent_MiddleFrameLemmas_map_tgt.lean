-- Prove2me | Theorems.hex_53.hex_c9.Thm_Formalism_L2_PairingIndexBounds_Ent_MiddleFrameLemmas_map_tgt
-- name    : Formalism.L2.PairingIndexBounds.Ent.MiddleFrameLemmas.map_tgt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T18:37:50.139426+00:00
-- url     : https://prove2.me/theorems/53c9a5b1-3e6a-5814-b1fe-8922d980e90f
-- title:
--   Middle Frame Lemmas: map tgt
-- statement:
--   The Middle Frame Lemmas construction uses the map tgt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/ProdItePow.lean#L461-L469
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/ProdItePow.lean#L461-L469

import Definitions.hex_0a.hex_42.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_NumericalIdentityScalar
import Definitions.hex_36.hex_63.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_EvalIdFrameRowAct
import Definitions.hex_78.hex_2f.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_CoefficientProductHolds
import Definitions.hex_79.hex_4d.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_ShapeEvenHolds
import Definitions.hex_9b.hex_43.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_HighestVectorFullHolds
import Definitions.hex_9b.hex_eb.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_ProdItePow
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_69.hex_b7.Thm_Formalism_L2_PairingIndexBounds_Ent_szT_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Ent
open Formalism.GradedWeylDivisibility Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.L2.G.Model.TS
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
open Formalism.L2.PairingIndexBounds.Ent.MiddleFrameLemmas
variable {p : ℕ} [Fact p.Prime] (X : Sys p) (Kc : Type) [Field Kc] [Algebra (K0 p) Kc] [Algebra X.G.Kf Kc] [CharZero Kc]
omit [Algebra (K0 p) Kc] [CharZero Kc]

theorem Formalism.L2.PairingIndexBounds.Ent.MiddleFrameLemmas.map_tgt (j : ℕ) (i0 : X.Pl → ℕ) (H : BX X → Matrix (Fin (NJ X (j + 1))) (Fin (NJ X (j + 1))) X.G.Kf)
    (I : ∀ (b : BX X) (k : Fin (cX X j b)), Fin (szT X j b k) → Fin (NJ X (j + 1))) :
    map (algebraMap X.G.Kf Kc) (∏ b, rename (emX X (j + 1) b)
      (rowAct X.G.Kf (H b * DgX X X.G.Kf j i0 b.1).transpose (bideterminant X.G.Kf (szT X j b) (szT_le X j b) (I b)))) =
    ∏ b, rename (emX X (j + 1) b) (rowAct Kc ((H b).map (algebraMap X.G.Kf Kc) * DgX X Kc j i0 b.1).transpose
      (bideterminant Kc (szT X j b) (szT_le X j b) (I b))) := by sorry
