-- Prove2me | Theorems.hex_c1.hex_aa.Thm_GlobalTheory_ptRel_map
-- name    : GlobalTheory.ptRel_map
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:34:51.146496+00:00
-- url     : https://prove2.me/theorems/c1aad585-9155-5ab7-9899-0efd9b2fc24c
-- title:
--   Global Theory: pt Rel map
-- statement:
--   The Global Theory construction uses the pt Rel map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedPointRelationFieldExt.lean#L40-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedPointRelationFieldExt.lean#L40-L51

import Mathlib
import Definitions.hex_92.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecializationMapCompUniversalSection
import Definitions.hex_0b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedPointRelationFieldExt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.CxPts
  GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.GalCarry
set_option autoImplicit false
noncomputable section
open GlobalTheory
open GlobalTheory.GalCarryBC

theorem GlobalTheory.ptRel_map : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Z : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Model Xo c β) (T : Tw Z) (F : Type) [Field F] (e : F ≃+* c.F) (C C' : FlagCpt Z e) (K K' : Type) [Field K] [Field K'] (ν : K →+* K') (p : Sp K ⟶ C.Y.X) (p' : Sp K ⟶ C'.Y.X), T.PtRel C C' p p' → T.PtRel C C' (spMap ν ≫ p) (spMap ν ≫ p') := by sorry
