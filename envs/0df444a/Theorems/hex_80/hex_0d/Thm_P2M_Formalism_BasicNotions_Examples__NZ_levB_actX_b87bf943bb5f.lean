-- Prove2me | Theorems.hex_80.hex_0d.Thm_P2M_Formalism_BasicNotions_Examples__NZ_levB_actX_b87bf943bb5f
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_levB_actX_b87bf943bb5f
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:55:43.329508+00:00
-- url     : https://prove2.me/theorems/800d4940-bc1a-5aa3-9b53-9ac54eb9d109
-- title:
--   P2 M Formalism Basic Notions Examples  NZ lev B act X b87bf943bb5f: P2 M Formalism Basic Notions Examples  NZ lev B act X b87bf943bb5f
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ lev B act X b87bf943bb5f construction uses the P2 M Formalism Basic Notions Examples  NZ lev B act X b87bf943bb5f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZLevH.lean#L67-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZLevH.lean#L67-L67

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

theorem P2M_Formalism_BasicNotions_Examples__NZ_levB_actX_b87bf943bb5f (γ : ↥(Γsub P hp)) : (levB P hp).actX γ = P.natAct γ.1.1 := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«levB_actX» := P2M_Formalism_BasicNotions_Examples__NZ_levB_actX_b87bf943bb5f
