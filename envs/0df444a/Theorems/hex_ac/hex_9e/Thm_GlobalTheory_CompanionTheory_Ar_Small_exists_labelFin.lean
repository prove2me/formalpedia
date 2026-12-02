-- Prove2me | Theorems.hex_ac.hex_9e.Thm_GlobalTheory_CompanionTheory_Ar_Small_exists_labelFin
-- name    : GlobalTheory.CompanionTheory.Ar.Small.exists_labelFin
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T09:38:21.874248+00:00
-- url     : https://prove2.me/theorems/ac9ec57f-2f84-5640-a062-7ae3c5e4a1d3
-- title:
--   Small: exists label Fin
-- statement:
--   The Small construction uses the exists label Fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/ConjEmbRtOfNe.lean#L100-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/ConjEmbRtOfNe.lean#L100-L104

import Mathlib
import Definitions.hex_71.hex_89.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsCombAt
import Definitions.hex_db.hex_23.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_TowerOrigin
import Definitions.hex_4e.hex_0f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_OverLaUnique
import Definitions.hex_6b.hex_5c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ConjEmbRtOfNe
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

theorem GlobalTheory.CompanionTheory.Ar.Small.exists_labelFin (D : Datum H) (σ : E →+* ℂ) (i : Fin (D.mult σ)) :
    ∃ (s : CMType H ⊕ CMType H) (k : Fin (labelRk D s)),
      (⟨labelC s, labelFin D s k⟩ : Σ τ : E →+* ℂ, Fin (D.mult τ)) = ⟨σ, i⟩ := by sorry
