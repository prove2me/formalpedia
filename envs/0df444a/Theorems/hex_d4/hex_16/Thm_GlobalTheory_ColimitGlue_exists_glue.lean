-- Prove2me | Theorems.hex_d4.hex_16.Thm_GlobalTheory_ColimitGlue_exists_glue
-- name    : GlobalTheory.ColimitGlue.exists_glue
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:37:09.999818+00:00
-- url     : https://prove2.me/theorems/d41659b0-90d7-53c8-bf17-db455a448b2e
-- title:
--   Colimit Glue: exists glue
-- statement:
--   The Colimit Glue construction uses the exists glue property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGlueToLocallyDirectedColimitOfBasis.lean#L12-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGlueToLocallyDirectedColimitOfBasis.lean#L12-L48

import Mathlib
import Definitions.hex_ae.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsSchemeOfThickenings
import Definitions.hex_f3.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PreimageUpOpen
import Definitions.hex_14.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGlueToLocallyDirectedColimitOfBasis
import Theorems.hex_45.hex_2f.Thm_GlobalTheory_ThickGlue_exists_glue

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
noncomputable section
open GlobalTheory GlobalTheory.ColimitGlue
set_option backward.isDefEq.respectTransparency false

theorem GlobalTheory.ColimitGlue.exists_glue {B₀ : Scheme.{0}} (𝒰 : Set B₀.Opens) (F : 𝒰 ⥤ Scheme.{0})
    [∀ {U V : 𝒰} (f : U ⟶ V), IsOpenImmersion (F.map f)] [(F ⋙ Scheme.forget).IsLocallyDirected]
    (X : Scheme.{0}) (G : B₀.Opens → X.Opens) (hG : Monotone G)
    (hbas : ∀ U ∈ 𝒰, ∀ V ∈ 𝒰, ∀ x : X, x ∈ G U → x ∈ G V → ∃ W ∈ 𝒰, x ∈ G W ∧ W ≤ U ∧ W ≤ V)
    (hc : ∀ x : X, ∃ U ∈ 𝒰, x ∈ G U)
    (e : ∀ U : 𝒰, (G U.1).toScheme ⟶ F.obj U)
    (hnat : ∀ {U V : 𝒰} (h : U.1 ≤ V.1),
      X.homOfLE (hG h) ≫ e V = e U ≫ F.map (homOfLE (show U ≤ V from h))) :
    ∃ j : X ⟶ colimit F, ∀ U : 𝒰, (G U.1).ι ≫ j = e U ≫ colimit.ι F U := by sorry
