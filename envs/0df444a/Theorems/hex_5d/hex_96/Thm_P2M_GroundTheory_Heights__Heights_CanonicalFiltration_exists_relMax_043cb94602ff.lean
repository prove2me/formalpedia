-- Prove2me | Theorems.hex_5d.hex_96.Thm_P2M_GroundTheory_Heights__Heights_CanonicalFiltration_exists_relMax_043cb94602ff
-- name    : P2M_GroundTheory_Heights__Heights_CanonicalFiltration_exists_relMax_043cb94602ff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:31:35.603145+00:00
-- url     : https://prove2.me/theorems/5d9628e9-cde1-55e9-8306-8286a6cd59a5
-- title:
--   P2 M Ground Theory Heights  Heights Canonical Filtration exists rel Max 043cb94602ff: P2 M Ground Theory Heights  Heights Canonical Filtration exists rel Max 043cb94602ff
-- statement:
--   The P2 M Ground Theory Heights  Heights Canonical Filtration exists rel Max 043cb94602ff construction uses the P2 M Ground Theory Heights  Heights Canonical Filtration exists rel Max 043cb94602ff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Slopes/PCanonicalFiltration.lean#L154-L219
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Slopes/PCanonicalFiltration.lean#L154-L219

import Mathlib
import Definitions.hex_15.hex_e5.Def_GroundTheory_HeightsAndTheta_Heights_Slopes
import Definitions.hex_f0.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_Slopes_StatementsSupInf
import Definitions.hex_fd.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_Slopes_PCanonicalFiltration
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open NumberField
noncomputable section
open GroundTheory.Heights₂.Heights.CanonicalFiltration
variable {K : Type} [Field K] [NumberField K] (E : HermitianBundle.{0} K)

theorem P2M_GroundTheory_Heights__Heights_CanonicalFiltration_exists_relMax_043cb94602ff (hfin : DegreeBoundedFinite.Statement) (hsub : DegreeSupInf.Statement)
    {F : Submodule (𝓞 K) E.carrier} (hF : E.Saturated F) (hFt : F < ⊤) :
    ∃ G, F < G ∧ E.Saturated G ∧ (∀ H, F < H → E.relSlope F H ≤ E.relSlope F G) ∧
      ∀ H, F < H → E.relSlope F H = E.relSlope F G → H ≤ G := by sorry

alias «GroundTheory».«Heights₂».«Heights».«CanonicalFiltration».«exists_relMax» := P2M_GroundTheory_Heights__Heights_CanonicalFiltration_exists_relMax_043cb94602ff
