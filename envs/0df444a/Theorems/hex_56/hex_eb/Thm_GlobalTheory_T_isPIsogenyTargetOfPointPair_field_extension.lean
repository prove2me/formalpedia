-- Prove2me | Theorems.hex_56.hex_eb.Thm_GlobalTheory_T_isPIsogenyTargetOfPointPair_field_extension
-- name    : GlobalTheory.T.isPIsogenyTargetOfPointPair_field_extension
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T07:32:36.166031+00:00
-- url     : https://prove2.me/theorems/56eb68f9-235f-5805-be93-8e5fdc560feb
-- title:
--   T: is PIsogeny Target Of Point Pair field extension
-- statement:
--   The T construction uses the is PIsogeny Target Of Point Pair field extension property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsPIsogenyTargetOfPointPairFieldExtensionStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsPIsogenyTargetOfPointPairFieldExtensionStatement.lean#L7-L8

import Mathlib
import Definitions.hex_a0.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPIsogenyTargetOfPointPairFieldExtension
import Definitions.hex_2d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsogTarget
import Definitions.hex_18.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPIsogenyTargetOfPointPairFieldExtensionStatement
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Hecke GlobalTheory.UPel.HT.ES
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isPIsogenyTargetOfPointPair_field_extension : ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (R : Type) [CommRing R] (b : Base D R) (N : ℕ) (M : Model b N) (c : ℕ) (k L : Type) [Field k] [Field L] (j : k →+* L) (ξ ζ : Sp k ⟶ M.X), CorrQF.IsogTarget M c ξ ζ → CorrQF.IsogTarget M c (spMap j ≫ ξ) (spMap j ≫ ζ) := by sorry
