-- Prove2me | Theorems.hex_93.hex_7f.Thm_GroundTheory_Arith_SchemeCoh_quotPowSC_shortExact
-- name    : GroundTheory.Arith.SchemeCoh.quotPowSC_shortExact
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T09:43:54.602693+00:00
-- url     : https://prove2.me/theorems/937ff981-ba69-502b-8dd7-3a9c8a7a3591
-- title:
--   Scheme Coh: quot Pow SC short Exact
-- statement:
--   The Scheme Coh construction uses the quot Pow SC short Exact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/FormalIdeal.lean#L136-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/FormalIdeal.lean#L136-L139

import Mathlib
import Definitions.hex_5d.hex_d4.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_HasFiniteBiproductsModules
import Definitions.hex_60.hex_f0.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_FormalIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits
universe u
noncomputable section
variable {X : Scheme.{u}}
variable {A : Type u} [CommRing A] [IsNoetherianRing A] [X.Over (Spec (.of A))]
attribute [local instance] algebraOfOver
variable (I : Ideal A) (F : X.Modules)

theorem GroundTheory.Arith.SchemeCoh.quotPowSC_shortExact (n : ℕ) : (quotPowSC I F n).ShortExact := by sorry
