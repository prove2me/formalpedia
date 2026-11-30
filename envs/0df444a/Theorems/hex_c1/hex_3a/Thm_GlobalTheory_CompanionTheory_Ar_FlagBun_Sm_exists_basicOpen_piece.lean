-- Prove2me | Theorems.hex_c1.hex_3a.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_Sm_exists_basicOpen_piece
-- name    : GlobalTheory.CompanionTheory.Ar.FlagBun.Sm.exists_basicOpen_piece
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:04:27.715583+00:00
-- url     : https://prove2.me/theorems/c13aa826-dd5f-41b5-8302-0b612f70585b
-- title:
--   Sm: exists basic Open piece
-- statement:
--   The Sm construction uses the exists basic Open piece property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PieceLocalizationAtElement.lean#L9-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PieceLocalizationAtElement.lean#L9-L80

import Mathlib
import Definitions.hex_0a.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProdUpdateDiv
import Definitions.hex_b8.hex_76.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIsLocalRingIsFractionRingStalk
import Definitions.hex_91.hex_89.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GermGenPtInjectiveRangeRegAtStatement
import Definitions.hex_21.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PieceLocalizationAtElement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun GlobalTheory.CompanionTheory.Ar.FlagBun.Sm
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun GlobalTheory.CompanionTheory.Ar.FlagBun.Sm

theorem GlobalTheory.CompanionTheory.Ar.FlagBun.Sm.exists_basicOpen_piece (X : Scheme.{0}) (Ω : Type) [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X)
    (U : X.Opens) (R : Subring Ω) (a : Ω) (hc : IsCptGen ξ) (hP : IsPiece ξ U R) (haR : a ∈ R)
    (ha0 : a ≠ 0) :
    ∃ U' : X.Opens, IsPiece ξ U' (locSub R a) ∧ ∀ q : Cpt ξ, q.1 ∈ U' ↔ q.1 ∈ U ∧ unitAt ξ q a := by sorry
