-- Prove2me | Theorems.hex_53.hex_a2.Thm_GlobalTheory_ShFam_GalCarry_prodPow_relab
-- name    : GlobalTheory.ShFam.GalCarry.prodPow_relab
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:33:03.091587+00:00
-- url     : https://prove2.me/theorems/53a2eca0-0c23-538f-9426-5338d1603e52
-- title:
--   Gal Carry: prod Pow relab
-- statement:
--   The Gal Carry construction uses the prod Pow relab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedGenericRelationDegrees.lean#L28-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedGenericRelationDegrees.lean#L28-L36

import Definitions.hex_92.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecializationMapCompUniversalSection
import Definitions.hex_e3.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedGenericRelationDegrees
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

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
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Z : Model Xo c β}

theorem GlobalTheory.ShFam.GalCarry.prodPow_relab (T : Tw Z) {A B : Type} [CommGroup A] [CommGroup B] (h : A →* B)
    (t t₀ : ∀ τ : E →+* ℂ, Fin (Dw.mult τ) → B) (t' : ∀ τ : E →+* ℂ, Fin (Dw.mult τ) → A) (n n' : Letter Dw → ℤ)
    (ht : ∀ τ i, t (T.emb τ) (T.ix i) = h (t' τ i) * t₀ τ i) (hn : ∀ z, n' (T.letter z) = n z) :
    prodPow t n' = h (prodPow t' n) * prodPow t₀ n := by sorry
