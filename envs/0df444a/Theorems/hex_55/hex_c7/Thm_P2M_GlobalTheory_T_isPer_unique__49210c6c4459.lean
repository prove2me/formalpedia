-- Prove2me | Theorems.hex_55.hex_c7.Thm_P2M_GlobalTheory_T_isPer_unique__49210c6c4459
-- name    : P2M_GlobalTheory_T_isPer_unique__49210c6c4459
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T16:38:40.062951+00:00
-- url     : https://prove2.me/theorems/55c77e48-23fc-4acc-b07f-357bc734c193
-- title:
--   P2 M Global Theory T is Per unique  49210c6c4459: P2 M Global Theory T is Per unique  49210c6c4459
-- statement:
--   The P2 M Global Theory T is Per unique  49210c6c4459 construction uses the P2 M Global Theory T is Per unique  49210c6c4459 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsPerUniqueStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsPerUniqueStatement.lean#L8-L9

import Mathlib
import Definitions.hex_11.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPerUnique
import Definitions.hex_de.hex_63.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioCover
import Definitions.hex_03.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPerUniqueStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.CechDR GlobalTheory.CechPer
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_isPer_unique__49210c6c4459 : ∀ (A : Over (Sp ℂ)) [GrpObj A] (g : ℕ) (L : LB A.left) (u : HolUnif A L g), ∀ x q q', IsPer u.ex u.Λ x q → IsPer u.ex u.Λ x q' → q = q' := by sorry

alias «GlobalTheory».«T».«isPer_unique'» := P2M_GlobalTheory_T_isPer_unique__49210c6c4459
