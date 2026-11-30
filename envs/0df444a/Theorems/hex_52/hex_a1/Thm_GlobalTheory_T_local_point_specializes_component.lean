-- Prove2me | Theorems.hex_52.hex_a1.Thm_GlobalTheory_T_local_point_specializes_component
-- name    : GlobalTheory.T.local_point_specializes_component
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:28:08.855135+00:00
-- url     : https://prove2.me/theorems/52a1621d-0b00-582d-86b7-d20cc739f599
-- title:
--   T: local point specializes component
-- statement:
--   The T construction uses the local point specializes component property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LocalPointSpecializesComponentStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LocalPointSpecializesComponentStatement.lean#L10-L11

import Mathlib
import Definitions.hex_4c.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalPointSpecializesComponent
import Mathlib
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_9c.hex_41.Def_Formalism_LocalToGlobal_ProjectiveLattices_VAtVNeBot
import Definitions.hex_e6.hex_74.Def_Formalism_LocalToGlobal_ProjectiveLattices_RulInst
import Definitions.hex_e3.hex_00.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StableEig
import Definitions.hex_07.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalPointSpecializesComponentStatement
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.LocFn
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.local_point_specializes_component : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (U : Set (Xo.XF c)) (O : Type) [CommRing O] (β : O →+* c.F) (Y : Model Xo c β) (Z : CptOver Y U) (T : Type) [CommRing T] [IsLocalRing T] (y : Sp T ⟶ Xo.XF c) (c₀ : c.F →+* T), y ≫ pullback.snd _ _ = spMap c₀ → centre y ∈ U → ∃ (h : genPt (Z.ξ₀ ≫ Y.j) ⤳ centre (y ≫ Y.j)) (κ : c.F →+* Y.X.presheaf.stalk (centre (y ≫ Y.j))), (genMap (Z.ξ₀ ≫ Y.j) ⟨_, h⟩).comp κ = Z.inc ∧ (Scheme.stalkClosedPointTo (y ≫ Y.j)).hom.comp κ = c₀ := by sorry
