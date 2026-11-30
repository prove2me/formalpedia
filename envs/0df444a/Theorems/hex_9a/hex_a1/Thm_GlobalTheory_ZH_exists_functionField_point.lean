-- Prove2me | Theorems.hex_9a.hex_a1.Thm_GlobalTheory_ZH_exists_functionField_point
-- name    : GlobalTheory.ZH.exists_functionField_point
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:33:35.130283+00:00
-- url     : https://prove2.me/theorems/9aa16b8a-5ce2-525d-bdcf-fdef7a98ac86
-- title:
--   ZH: exists function Field point
-- statement:
--   The ZH construction uses the exists function Field point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsFunctionFieldOfIsDominant.lean#L10-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsFunctionFieldOfIsDominant.lean#L10-L24

import Mathlib
import Definitions.hex_78.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsHomOpenPart
import Definitions.hex_9d.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFunctionFieldOfIsDominant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH
open GlobalTheory GlobalTheory.ZH
open GlobalTheory.Points

theorem GlobalTheory.ZH.exists_functionField_point (X : Scheme.{0}) [IsIntegral X] :
    ∃ (K : Type) (_ : Field K) (pt : Sp K ⟶ X), (∀ w, pt w = genericPoint X) ∧
      ∀ x : K, ∃ (U : X.Opens) (f : Γ(X, U)), (U : Set X).Nonempty ∧ valF pt U f = x := by sorry
