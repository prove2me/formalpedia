-- Prove2me | Theorems.hex_72.hex_7d.Thm_P2M_Formalism_BasicNotions_Examples__NZ_natAct_self_inv_ee6d2936f9c9
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_natAct_self_inv_ee6d2936f9c9
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:18:43.82541+00:00
-- url     : https://prove2.me/theorems/727dbde7-7178-52ec-9155-478301b59a32
-- title:
--   P2 M Formalism Basic Notions Examples  NZ nat Act self inv ee6d2936f9c9: P2 M Formalism Basic Notions Examples  NZ nat Act self inv ee6d2936f9c9
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ nat Act self inv ee6d2936f9c9 construction uses the P2 M Formalism Basic Notions Examples  NZ nat Act self inv ee6d2936f9c9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZLevH.lean#L22-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZLevH.lean#L22-L24

import Definitions.hex_ba.hex_3d.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevG
import Definitions.hex_97.hex_f1.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_DeterminantTwistRowActionMem
import Definitions.hex_7c.hex_41.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevH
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
  [CharZero Kf] (P : Places p O Kf) (hp : (p : Kf) ≠ 0)

theorem P2M_Formalism_BasicNotions_Examples__NZ_natAct_self_inv_ee6d2936f9c9 (A : ∀ v, GL (Fin (P.m + 1)) (P.Qq v)) (x : P.Xsp) : P.natAct A (P.natAct A⁻¹ x) = x := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«natAct_self_inv» := P2M_Formalism_BasicNotions_Examples__NZ_natAct_self_inv_ee6d2936f9c9
