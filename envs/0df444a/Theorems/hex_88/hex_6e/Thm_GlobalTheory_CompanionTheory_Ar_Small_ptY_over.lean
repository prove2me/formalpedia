-- Prove2me | Theorems.hex_88.hex_6e.Thm_GlobalTheory_CompanionTheory_Ar_Small_ptY_over
-- name    : GlobalTheory.CompanionTheory.Ar.Small.ptY_over
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T09:38:20.078995+00:00
-- url     : https://prove2.me/theorems/886e616b-82ad-5665-aa47-dc7613e90206
-- title:
--   Small: pt Y over
-- statement:
--   The Small construction uses the pt Y over property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/ConjEmbRtOfNe.lean#L132-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/ConjEmbRtOfNe.lean#L132-L134

import Mathlib
import Definitions.hex_71.hex_89.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsCombAt
import Definitions.hex_db.hex_23.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_TowerOrigin
import Definitions.hex_4e.hex_0f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_OverLaUnique
import Definitions.hex_6b.hex_5c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ConjEmbRtOfNe
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Small
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open Formalism.L2.Pj (FrPt FrMap Rul evR sOf embK Ix FromTest EvalWD IsNatural TRing)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
variable {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
variable {S : Type} [CommRing S] [Algebra c.F S]
variable (Y : Model Xo c β)

theorem GlobalTheory.CompanionTheory.Ar.Small.ptY_over (y : FrPt Xo c S) : ptY Y y ≫ Y.s = spMap ((algebraMap c.F S).comp β) := by sorry
