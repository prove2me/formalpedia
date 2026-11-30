-- Prove2me | Theorems.hex_af.hex_62.Thm_GlobalTheory_CompanionTheory_Ar_HT_isPrimitiveRoot_map_of_charZero
-- name    : GlobalTheory.CompanionTheory.Ar.HT.isPrimitiveRoot_map_of_charZero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T09:40:36.86813+00:00
-- url     : https://prove2.me/theorems/af621411-7ac7-54d0-8844-1f8859c7df76
-- title:
--   HT: is Primitive Root map of char Zero
-- statement:
--   The HT construction uses the is Primitive Root map of char Zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/HodgeTateConstantDividesPSq.lean#L10-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/HodgeTateConstantDividesPSq.lean#L10-L22

import Mathlib
import Definitions.hex_17.hex_75.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_HodgeTateNormComparison
import Definitions.hex_ad.hex_a8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_IsPolLatticePlane
import Definitions.hex_4f.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PrimRootSubOnePowAssociated
import Definitions.hex_08.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HodgeTateConstantDividesPSq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField GlobalTheory.CompanionTheory.Ar.HT TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HT

theorem GlobalTheory.CompanionTheory.Ar.HT.isPrimitiveRoot_map_of_charZero {A C : Type} [CommRing A] [IsDomain A] [Field C] [CharZero C]
    (ψ : A →+* C) (p : ℕ) [hp : Fact p.Prime] {ζ : A} (hζ : IsPrimitiveRoot ζ p) :
    IsPrimitiveRoot (ψ ζ) p := by sorry
