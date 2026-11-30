-- Prove2me | Theorems.hex_ab.hex_df.Thm_P2M_Formalism_BasicNotions_Examples__NZ_Fb_li_e8ab3baa2e7c
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_Fb_li_e8ab3baa2e7c
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T16:29:52.239164+00:00
-- url     : https://prove2.me/theorems/abdf0054-2673-575e-95e6-6c3d025bd472
-- title:
--   P2 M Formalism Basic Notions Examples  NZ Fb li e8ab3baa2e7c: P2 M Formalism Basic Notions Examples  NZ Fb li e8ab3baa2e7c
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ Fb li e8ab3baa2e7c construction uses the P2 M Formalism Basic Notions Examples  NZ Fb li e8ab3baa2e7c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZLevK.lean#L107-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZLevK.lean#L107-L119

import Definitions.hex_23.hex_9f.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevJ
import Definitions.hex_ee.hex_87.Def_Formalism_SharpRestriction_GrowthBounds_TensorLatticeBounds_ExampleFunctionModuleEqSpan
import Definitions.hex_8a.hex_03.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevK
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
  [CharZero Kf] (P : Places p O Kf) (hp : (p : Kf) ≠ 0) (C : Type) [Fintype C] [DecidableEq C]
variable (v0 : Fin P.nV)
include v0

theorem P2M_Formalism_BasicNotions_Examples__NZ_Fb_li_e8ab3baa2e7c : LinearIndependent Kf (Fb P hp C) := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«Fb_li» := P2M_Formalism_BasicNotions_Examples__NZ_Fb_li_e8ab3baa2e7c
