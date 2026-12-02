-- Prove2me | Theorems.hex_6f.hex_4c.Thm_P2M_GlobalTheory_EtC_WExactColim_altM_comp__fb98e7162479
-- name    : P2M_GlobalTheory_EtC_WExactColim_altM_comp__fb98e7162479
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T10:27:02.402069+00:00
-- url     : https://prove2.me/theorems/6f4c1de7-7c05-56ec-8397-bd7bbbad70fb
-- title:
--   P2 M Global Theory Et C WExact Colim alt M comp  fb98e7162479: P2 M Global Theory Et C WExact Colim alt M comp  fb98e7162479
-- statement:
--   The P2 M Global Theory Et C WExact Colim alt M comp  fb98e7162479 construction uses the P2 M Global Theory Et C WExact Colim alt M comp  fb98e7162479 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WExactColimit.lean#L30-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WExactColimit.lean#L30-L34

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_cd.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PreservesFilteredColimitsAddCommGrpIffElementsStatement
import Definitions.hex_6a.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WExactColimit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.WExactColim

theorem P2M_GlobalTheory_EtC_WExactColim_altM_comp__fb98e7162479 {T : Type 1} [Category.{0} T] {X Y Z : CosimplicialObject T} (g : X ⟶ Y) (h : Y ⟶ Z)
    (g' : X ⟶ Z) (e : g ≫ h = g') (F : T ⥤ AddCommGrpCat.{1}) (n : ℕ) (w : (altC X F).X n) :
    (altM h F).f n ((altM g F).f n w) = (altM g' F).f n w := by sorry

alias «GlobalTheory».«EtC».«WExactColim».«altM_comp'» := P2M_GlobalTheory_EtC_WExactColim_altM_comp__fb98e7162479
