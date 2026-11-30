-- Prove2me | Theorems.hex_5b.hex_a1.Thm_PositivityTheory_HtPt_Twhopf_prime_eq_bot_or_max
-- name    : PositivityTheory.HtPt.Twhopf.prime_eq_bot_or_max
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T11:29:21.55534+00:00
-- url     : https://prove2.me/theorems/5ba1c442-7309-55fd-b55b-69d806ae9b9e
-- title:
--   Twhopf: prime eq bot or max
-- statement:
--   The Twhopf construction uses the prime eq bot or max property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/TwhopfFin.lean#L118-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/TwhopfFin.lean#L118-L131

import Mathlib
import Definitions.hex_c2.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinitePartLePreimageOfClosedFibreSubset
import Definitions.hex_38.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_PadicIntAlgebraOfIsAdicCompleteMatrixUnique
import Definitions.hex_a4.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsFinOpenSubOfFinite
import Definitions.hex_11.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FinitePointExtendsSection
import Definitions.hex_0d.hex_f6.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_TwhopfFin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open GlobalTheory.CompanionTheory.Ar.BT
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Twhopf

theorem PositivityTheory.HtPt.Twhopf.prime_eq_bot_or_max : ∀ (C : Type) [Field C] (v : Valuation C NNReal) (O : Type) [CommRing O] [IsDomain O] [Algebra O C] [IsLocalRing O], v.Integers O → ∀ P : Ideal O, P.IsPrime → P = ⊥ ∨ P = IsLocalRing.maximalIdeal O := by sorry
