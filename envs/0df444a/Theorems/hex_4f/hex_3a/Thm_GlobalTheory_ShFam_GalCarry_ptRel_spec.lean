-- Prove2me | Theorems.hex_4f.hex_3a.Thm_GlobalTheory_ShFam_GalCarry_ptRel_spec
-- name    : GlobalTheory.ShFam.GalCarry.ptRel_spec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:49:36.764601+00:00
-- url     : https://prove2.me/theorems/4f3a09f4-50bc-57bd-832c-a3b89098f91c
-- title:
--   Gal Carry: pt Rel spec
-- statement:
--   The Gal Carry construction uses the pt Rel spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedRelationValuationExtends.lean#L12-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedRelationValuationExtends.lean#L12-L61

import Mathlib
import Definitions.hex_92.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecializationMapCompUniversalSection
import Definitions.hex_91.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CarriedFrameTriangularThroughStalkFrames
import Definitions.hex_28.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpecOfAnypoint
import Definitions.hex_bc.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedRelationValuationExtends
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.GalCarry
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.GalCarry

theorem GlobalTheory.ShFam.GalCarry.ptRel_spec : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Z : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Model Xo c β) (T : Tw Z) (F : Type) [Field F] (e : F ≃+* c.F) (C C' : FlagCpt Z e) (V : Type) [CommRing V] [IsDomain V] [ValuationRing V] (L : Type) [Field L] (ν : V →+* L) (k : Type) [Field k] (r : V →+* k) (q : Sp V ⟶ C.Y.X) (q' : Sp V ⟶ C'.Y.X), Function.Injective ν → RingHom.ker r = IsLocalRing.maximalIdeal V → T.PtRel C C' (spMap ν ≫ q) (spMap ν ≫ q') → T.PtRel C C' (spMap r ≫ q) (spMap r ≫ q') := by sorry
