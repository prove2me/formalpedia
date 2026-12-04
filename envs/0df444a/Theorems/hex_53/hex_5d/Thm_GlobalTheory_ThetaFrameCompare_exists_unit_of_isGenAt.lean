-- Prove2me | Theorems.hex_53.hex_5d.Thm_GlobalTheory_ThetaFrameCompare_exists_unit_of_isGenAt
-- name    : GlobalTheory.ThetaFrameCompare.exists_unit_of_isGenAt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T20:41:05.195504+00:00
-- url     : https://prove2.me/theorems/535d89f1-7a45-5b30-8444-c4aa193417b9
-- title:
--   Theta Frame Compare: exists unit of is Gen At
-- statement:
--   The Theta Frame Compare construction uses the exists unit of is Gen At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ThetaFrameAllOfThetaFrame.lean#L69-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ThetaFrameAllOfThetaFrame.lean#L69-L75

import Mathlib
import Definitions.hex_88.hex_6a.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntFrames
import Definitions.hex_d8.hex_7f.Def_Formalism_LocalToGlobal_ProjectiveLattices_GenFrPfS
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_02.hex_cb.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_ThetaFramePullback
import Definitions.hex_7d.hex_36.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ThetaFrameAllOfThetaFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.ThetaFrameCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.ThetaFramePullback
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l}

theorem GlobalTheory.ThetaFrameCompare.exists_unit_of_isGenAt {S : Type} [CommRing S] {x : Sp S ⟶ Xo.X} {s s₀ : LB.Sec (PPx x)}
    (hs : IsGenAt x s) (h₀ : IsGenAt x s₀) : ∃ u : Sˣ, ∀ i, s.f i = scal x (u : S) i * s₀.f i := by sorry
