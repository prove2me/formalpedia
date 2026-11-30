-- Prove2me | Theorems.hex_a6.hex_5d.Thm_P2M_Formalism_MainNotions_WeilJacquetShalikaLaw_Proof_notInert_of__b8856d503aff
-- name    : P2M_Formalism_MainNotions_WeilJacquetShalikaLaw_Proof_notInert_of__b8856d503aff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:03:59.089712+00:00
-- url     : https://prove2.me/theorems/a65d6bc6-cee1-5b53-b241-675d1c1e64bb
-- title:
--   P2 M Formalism Main Notions Weil Jacquet Shalika Law Proof not Inert of  b8856d503aff: P2 M Formalism Main Notions Weil Jacquet Shalika Law Proof not Inert of  b8856d503aff
-- statement:
--   The P2 M Formalism Main Notions Weil Jacquet Shalika Law Proof not Inert of  b8856d503aff construction uses the P2 M Formalism Main Notions Weil Jacquet Shalika Law Proof not Inert of  b8856d503aff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/AdmissibleIntegers/StatementsOfRemainingBound.lean#L20-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/AdmissibleIntegers/StatementsOfRemainingBound.lean#L20-L23

import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_98.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_TopChoiceBounds
import Definitions.hex_ba.hex_39.Def_Formalism_SharpRestriction_GrowthBounds_AdmissibleIntegers_StatementsOfRemainingBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField IsDedekindDomain Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.G Formalism.MainNotions Formalism.MainNotions.WeilJacquetShalikaLaw
open Formalism Formalism.MainNotions Formalism.MainNotions.WeilJacquetShalikaLaw Formalism.MainNotions.WeilJacquetShalikaLaw.Proof
variable {D : D7} {L : SizeData₂ D} {X : Inst D L} {Y : LatInst D} {K : Consts} {c : LatCmp D} {Dx : DivX D} {T : TwForms D}
  {lev : LevelData D} {Xe : ErrX D} {ce : ErrC} {sp : ℝ}

theorem P2M_Formalism_MainNotions_WeilJacquetShalikaLaw_Proof_notInert_of__b8856d503aff (p : ℕ) (hp : p.Prime) (h3 : p ∣ D.host.condN) : ¬ (IsResidueClassZero D p ∨ IsSg D p) := by sorry

alias «Formalism».«MainNotions».«WeilJacquetShalikaLaw».«Proof».«notInert_of'» := P2M_Formalism_MainNotions_WeilJacquetShalikaLaw_Proof_notInert_of__b8856d503aff
