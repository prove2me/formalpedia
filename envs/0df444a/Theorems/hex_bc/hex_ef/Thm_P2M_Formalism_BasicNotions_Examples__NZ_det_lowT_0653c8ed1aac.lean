-- Prove2me | Theorems.hex_bc.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__NZ_det_lowT_0653c8ed1aac
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_det_lowT_0653c8ed1aac
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T16:48:04.443876+00:00
-- url     : https://prove2.me/theorems/bcef7550-d81c-5e2d-a079-93cb9db973c8
-- title:
--   P2 M Formalism Basic Notions Examples  NZ det low T 0653c8ed1aac: P2 M Formalism Basic Notions Examples  NZ det low T 0653c8ed1aac
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ det low T 0653c8ed1aac construction uses the P2 M Formalism Basic Notions Examples  NZ det low T 0653c8ed1aac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZLevG.lean#L70-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZLevG.lean#L70-L72

import Definitions.hex_d4.hex_8b.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevF
import Definitions.hex_90.hex_0d.Def_Formalism_SharpRestriction_GrowthBounds_TensorLatticeBounds_DataForm
import Definitions.hex_ba.hex_3d.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevG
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
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open Formalism.GradedWeylDivisibility Formalism.MainNotions.G Formalism.L2.G.Model Formalism.MainNotions.G.LatticeSystems
variable {p : ℕ} {O Kf : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  [CharZero Kf] (P : Places p O Kf)

theorem P2M_Formalism_BasicNotions_Examples__NZ_det_lowT_0653c8ed1aac {k : ℕ} {R : Type*} [CommRing R] (A : Matrix (Fin k) (Fin k) R) (hA : LowT A) :
    A.det = ∏ i, A i i := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«det_lowT» := P2M_Formalism_BasicNotions_Examples__NZ_det_lowT_0653c8ed1aac
