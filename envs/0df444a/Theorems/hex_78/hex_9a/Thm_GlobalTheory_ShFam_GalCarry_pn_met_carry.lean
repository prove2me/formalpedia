-- Prove2me | Theorems.hex_78.hex_9a.Thm_GlobalTheory_ShFam_GalCarry_pn_met_carry
-- name    : GlobalTheory.ShFam.GalCarry.pn_met_carry
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:48:37.337125+00:00
-- url     : https://prove2.me/theorems/789a4f0e-5c2f-54aa-a3b8-7aa9f24e12f3
-- title:
--   Gal Carry: pn met carry
-- statement:
--   The Gal Carry construction uses the pn met carry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedGenericRelationDegrees.lean#L44-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedGenericRelationDegrees.lean#L44-L103

import Definitions.hex_92.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecializationMapCompUniversalSection
import Definitions.hex_e3.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedGenericRelationDegrees
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.GalCarry
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.GalCarry
open GlobalTheory.ShFam GlobalTheory.GradedNorm GlobalTheory.ProjVar.Var

theorem GlobalTheory.ShFam.GalCarry.pn_met_carry : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Z : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Model Xo c β) (T : Tw Z) (F : Type) [Field F] [NumberField F] (e : F ≃+* c.F) (C C' : FlagCpt Z e) (φ : C.Y.X ≅ C'.Y.X) (ψ : C'.Y.Fn →+* C.Y.Fn) (t₀ : ∀ τ : E →+* ℂ, Fin (Dw.mult τ) → C.Y.Fnˣ) (n n' : Letter Dw → ℤ) (σ : F →+* ℂ) (G G' : EigMet Z (embOf e σ)), T.LocRel C C' φ ψ t₀ → (∀ z, n' (T.letter z) = n z) → (∀ y, T.MetAt y G G') → ∀ (p : GlobalTheory.TrueGeo.Pts C.Y σ) (p' : GlobalTheory.TrueGeo.Pts C'.Y σ), p'.1 = p.1 ≫ φ.hom → ∀ g : C'.Y.Fnˣ, (divOf C' n).IsEqn (under p') g → (GlobalTheory.TrueGeo.cxSt F).pn C.Y σ (divOf C n') (C.met G' n') ((GlobalTheory.TrueGeo.cxSt F).cx C.Y σ ((Units.map (ψ : C'.Y.Fn →* C.Y.Fn) g * prodPow t₀ n)⁻¹ : C.Y.Fnˣ)) p = (GlobalTheory.TrueGeo.cxSt F).pn C'.Y σ (divOf C' n) (C'.met G n) ((GlobalTheory.TrueGeo.cxSt F).cx C'.Y σ (g⁻¹ : C'.Y.Fnˣ)) p' := by sorry
