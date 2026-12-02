-- Prove2me | Theorems.hex_cf.hex_9d.Thm_CrystallineSemistableComparison_Onto_FormNaturality_cl_mor
-- name    : CrystallineSemistableComparison.Onto.FormNaturality.cl_mor
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T11:18:41.344369+00:00
-- url     : https://prove2.me/theorems/cf9d24d5-1492-52c1-bf9a-ed7026c7d3bf
-- title:
--   Form Naturality: cl mor
-- statement:
--   The Form Naturality construction uses the cl mor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/RelativeLiftCosieves/OmNatB.lean#L45-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/RelativeLiftCosieves/OmNatB.lean#L45-L49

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

theorem CrystallineSemistableComparison.Onto.FormNaturality.cl_mor (u : Y ⟶ Z) (hu : u ≫ p = q) {V : Z.Opens} {V' : Y.Opens} (hV : V' ≤ u ⁻¹ᵁ V)
    (h : ∀ T, inU q V' T → inU p V ((smS u hu).G.obj T)) (T : (inU q V').FullSubcategory) (g : Sec p V) :
    (cl p V).v ⟨(smS u hu).G.obj T.obj, h _ T.property⟩ g = (cl q V').v T (phi u hu hV g) := by sorry
