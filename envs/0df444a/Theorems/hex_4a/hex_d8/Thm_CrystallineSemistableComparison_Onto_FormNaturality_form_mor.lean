-- Prove2me | Theorems.hex_4a.hex_d8.Thm_CrystallineSemistableComparison_Onto_FormNaturality_form_mor
-- name    : CrystallineSemistableComparison.Onto.FormNaturality.form_mor
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T11:18:30.833428+00:00
-- url     : https://prove2.me/theorems/4ad8c9d4-119a-515a-890e-2f5027a019d1
-- title:
--   Form Naturality: form mor
-- statement:
--   The Form Naturality construction uses the form mor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/RelativeLiftCosieves/OmNatB.lean#L51-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/RelativeLiftCosieves/OmNatB.lean#L51-L60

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

theorem CrystallineSemistableComparison.Onto.FormNaturality.form_mor (u : Y ⟶ Z) (hu : u ≫ p = q) {V : Z.Opens} {V' : Y.Opens} (hV : V' ≤ u ⁻¹ᵁ V)
    (h : ∀ T, inU q V' T → inU p V ((smS u hu).G.obj T)) {a : ℕ} (g₀ : Sec p V) (g : Fin a → Sec p V)
    (s : ComposableArrows (inU q V').FullSubcategory a) :
    (cl p V).form g₀ g (s ⋙ (morV u hu a h).G) =
      (cl q V').form (phi u hu hV g₀) (fun j => phi u hu hV (g j)) s := by sorry
