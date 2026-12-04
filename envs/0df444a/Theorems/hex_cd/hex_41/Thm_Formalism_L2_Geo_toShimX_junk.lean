-- Prove2me | Theorems.hex_cd.hex_41.Thm_Formalism_L2_Geo_toShimX_junk
-- name    : Formalism.L2.Geo.toShimX_junk
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T13:31:48.289181+00:00
-- url     : https://prove2.me/theorems/cd416542-aeed-5d54-a922-d464920a5212
-- title:
--   Geo: to Shim X junk
-- statement:
--   The Geo construction uses the to Shim X junk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/Inhabited.lean#L651-L652
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/Inhabited.lean#L651-L652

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

theorem Formalism.L2.Geo.toShimX_junk {Lev : Type} (w : Dat D Lev) (h : w.Indef) (hl) :
    toShimX (shimUJunk D jC w) h (Finset.univ.image D.host.g) hl = shimXJunk D jC w.N w.j h.1 h.2 := by sorry
