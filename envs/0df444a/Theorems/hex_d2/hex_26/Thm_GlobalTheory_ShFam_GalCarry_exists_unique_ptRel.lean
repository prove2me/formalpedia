-- Prove2me | Theorems.hex_d2.hex_26.Thm_GlobalTheory_ShFam_GalCarry_exists_unique_ptRel
-- name    : GlobalTheory.ShFam.GalCarry.exists_unique_ptRel
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:49:03.223716+00:00
-- url     : https://prove2.me/theorems/d2267f37-ed5d-5300-94d7-772c8c61654d
-- title:
--   Gal Carry: exists unique pt Rel
-- statement:
--   The Gal Carry construction uses the exists unique pt Rel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagTorusComponentPointRelation.lean#L56-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagTorusComponentPointRelation.lean#L56-L108

import Mathlib
import Definitions.hex_92.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecializationMapCompUniversalSection
import Definitions.hex_91.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CarriedFrameTriangularThroughStalkFrames
import Definitions.hex_3b.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsCompModel
import Definitions.hex_57.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagTorusComponentPointRelation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.CxPts
  GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.GalCarry
open GlobalTheory.ShFam.GalCarry.Partner

theorem GlobalTheory.ShFam.GalCarry.exists_unique_ptRel : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E]
    (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (O : Type)
    [CommRing O] (β : O →+* c.F) (Z : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Model Xo c β) (T : Tw Z) (F : Type) [Field F]
    (e : F ≃+* c.F) (σ : c.F →+* ℂ) (N : ℕ) (U : Formalism.L2.PjFree.Unf Xo c σ N) (Φ : FlagTor Z e U) (K : Type) [Field K]
    [IsAlgClosed K] (i : U.Comp) (p : Sp K ⟶ (Φ.C i).Y.X),
    ∃! q : Σ i' : U.Comp, (Sp K ⟶ (Φ.C i').Y.X), T.PtRel (Φ.C i) (Φ.C q.1) p q.2 := by sorry
