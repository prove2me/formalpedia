-- Prove2me | Theorems.hex_65.hex_37.Thm_Formalism_L2_Geo_tiedX_junk
-- name    : Formalism.L2.Geo.tiedX_junk
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T13:31:47.852502+00:00
-- url     : https://prove2.me/theorems/6537cd2d-e1cf-5613-82a1-f3bb487032bf
-- title:
--   Geo: tied X junk
-- statement:
--   The Geo construction uses the tied X junk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/Inhabited.lean#L726-L745
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/Inhabited.lean#L726-L745

import Definitions.hex_a4.hex_54.Def_Formalism_LocalToGlobal_LatticeGeometry_ShimuraSheafOfIndefiniteSubspace
import Definitions.hex_49.hex_c8.Def_Formalism_LocalToGlobal_LatticeGeometry_InhabLoc
import Definitions.hex_f4.hex_60.Def_Formalism_LocalToGlobal_LatticeGeometry_LevPrPrime
import Definitions.hex_d4.hex_53.Def_Formalism_LocalToGlobal_LatticeGeometry_ViewsB
import Definitions.hex_7c.hex_a7.Def_Formalism_LocalRingCardinality_SpanPowerMembership_UnitsPowSurjective
import Definitions.hex_d8.hex_bf.Def_Formalism_LocalRingCardinality_SpanPowerMembership_PlLBridge
import Definitions.hex_3c.hex_4b.Def_Formalism_LocalToGlobal_LatticeGeometry_Inhabited
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions MeasureTheory NumberField IsDedekindDomain Formalism.MainNotions.DIV.Inh Formalism.MainNotions.DIV.Inh.LocalProvisionModel
open Formalism Formalism.L2 Formalism.L2.Geo
variable (D : D7)
variable (jC : ∀ (p : ℕ) [Fact p.Prime], PlL D p → (DV.KW p →+* ℂ))
variable (X0 : DivX D)

theorem Formalism.L2.Geo.tiedX_junk : TiedX (jC := jC) (ng := ngJunk) (compatibleDivisorData D jC X0) (fun _ => Finset.univ.image D.host.g)
    (prime_of_mem_image D) () (fun p _ => Equiv.refl _) (fun w => shimUJunk D jC w) (fun _ _ _ => Equiv.refl _) := by sorry
