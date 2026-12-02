-- Prove2me | Theorems.hex_b1.hex_2a.Thm_CrystallineSemistableComparison_Onto_FormNaturality_uniqV
-- name    : CrystallineSemistableComparison.Onto.FormNaturality.uniqV
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T11:18:09.111323+00:00
-- url     : https://prove2.me/theorems/b12ad108-e07b-5630-97dd-a9861bb7bde9
-- title:
--   Form Naturality: uniq V
-- statement:
--   The Form Naturality construction uses the uniq V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/RelativeLiftCosieves/OmNatB.lean#L78-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/RelativeLiftCosieves/OmNatB.lean#L78-L87

import Definitions.hex_fd.hex_89.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_LiftsNonempty
import Definitions.hex_2a.hex_09.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_OmNatB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open Pb HT
open CrystallineSemistableComparison.Onto.FormNaturality
variable {K : Type} [Field K] {Z Y : Scheme.{0}} {p : Z ⟶ Spec (CommRingCat.of K)}
  {q : Y ⟶ Spec (CommRingCat.of K)}

theorem CrystallineSemistableComparison.Onto.FormNaturality.uniqV {V' : Y.Opens} {a : ℕ} (z : ∀ s : ComposableArrows (inU q V').FullSubcategory a, (s.obj (Fin.last a)).obj.B)
    (c c' : HV q V' a a)
    (hc : Rep ((thFil (smFun Y q) (a : ℤ)).res (inU q V').ι) ((thFil (smFun Y q) ((a : ℤ) + 1)).res (inU q V').ι) z c)
    (hc' : Rep ((thFil (smFun Y q) (a : ℤ)).res (inU q V').ι) ((thFil (smFun Y q) ((a : ℤ) + 1)).res (inU q V').ι) z c') :
    c = c' := by sorry
