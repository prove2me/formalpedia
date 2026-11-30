-- Prove2me | Theorems.hex_4a.hex_98.Thm_GlobalTheory_isUnramifiedAt_of_ramificationIdx_eq_one_of_isSeparable
-- name    : GlobalTheory.isUnramifiedAt_of_ramificationIdx_eq_one_of_isSeparable
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T18:48:41.081132+00:00
-- url     : https://prove2.me/theorems/4a980a8c-4c89-55a3-ad89-2b63441b1581
-- title:
--   Global Theory: is Unramified At of ramification Idx eq one of is Separable
-- statement:
--   The Global Theory construction uses the is Unramified At of ramification Idx eq one of is Separable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbhyankarDvrOfIsSeparable.lean#L13-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbhyankarDvrOfIsSeparable.lean#L13-L29

import Mathlib
import Definitions.hex_cd.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjoinRootXPowSubUniformizerIsDomainStatement
import Definitions.hex_c4.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjoinRootUniformiserIsDVRStatement
import Definitions.hex_8c.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalisationDvrTensorSeparableFiniteStatement
import Definitions.hex_76.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbhyankarRamificationIdxEqOneStatement
import Definitions.hex_31.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbhyankarResidueFieldIsSeparableStatement
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbhyankarDvrOfIsSeparable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
open GlobalTheory

theorem GlobalTheory.isUnramifiedAt_of_ramificationIdx_eq_one_of_isSeparable {R S : Type*} [CommRing R]
    [CommRing S] [Algebra R S] (p : Ideal R) [p.IsMaximal] (q : Ideal S) [q.IsMaximal]
    [q.LiesOver p] [Algebra.EssFiniteType R S] (h : q.ramificationIdx R = 1)
    (hs : Algebra.IsSeparable (R ⧸ p) (S ⧸ q)) :
    Algebra.IsUnramifiedAt R q := by sorry
