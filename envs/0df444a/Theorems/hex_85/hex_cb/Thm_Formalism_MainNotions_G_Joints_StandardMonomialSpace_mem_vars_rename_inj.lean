-- Prove2me | Theorems.hex_85.hex_cb.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_mem_vars_rename_inj
-- name    : Formalism.MainNotions.G.Joints.StandardMonomialSpace.mem_vars_rename_inj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:49:12.12023+00:00
-- url     : https://prove2.me/theorems/85cb8a18-94eb-4a6e-8f36-fb8eef7826f0
-- title:
--   Standard Monomial Space: mem vars rename inj
-- statement:
--   The Standard Monomial Space construction uses the mem vars rename inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L893-L899
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L893-L899

import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints Formalism.MainNotions.G.Joints.StandardMonomialSpace
open Formalism.MainNotions.G

theorem Formalism.MainNotions.G.Joints.StandardMonomialSpace.mem_vars_rename_inj {R σ τ : Type} [CommRing R] (f : σ → τ) (hf : Function.Injective f) (p : MvPolynomial σ R)
    {u : σ} (hu : u ∈ p.vars) : f u ∈ (rename f p).vars := by sorry
