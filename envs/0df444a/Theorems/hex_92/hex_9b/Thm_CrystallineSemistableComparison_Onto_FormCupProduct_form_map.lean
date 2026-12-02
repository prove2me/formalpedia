-- Prove2me | Theorems.hex_92.hex_9b.Thm_CrystallineSemistableComparison_Onto_FormCupProduct_form_map
-- name    : CrystallineSemistableComparison.Onto.FormCupProduct.form_map
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T11:16:59.747225+00:00
-- url     : https://prove2.me/theorems/929bbda8-6077-59f0-8d90-72bc00dbbc2f
-- title:
--   Form Cup Product: form map
-- statement:
--   The Form Cup Product construction uses the form map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/RelativeLiftCosieves/FormCup.lean#L73-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/RelativeLiftCosieves/FormCup.lean#L73-L83

import Definitions.hex_d8.hex_5a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FirstChernCoboundary
import Definitions.hex_08.hex_b0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_TotPairing
import Definitions.hex_d0.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StCocycle
import Definitions.hex_a9.hex_39.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_FormCup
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
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto CrystallineSemistableComparison.Onto.FormCupProduct
open CrystallineSemistableComparison.Onto Pb HT
variable {K : Type} [Field K] {Z : Scheme.{0}} {q : Z ⟶ Spec (CommRingCat.of K)} {V : Z.Opens}

theorem CrystallineSemistableComparison.Onto.FormCupProduct.form_map (Λ : Lifts q V) {m n : ℕ} (s : ComposableArrows (inU q V).FullSubcategory n)
    (e : Fin (m + 1) → Fin (n + 1)) (he : Monotone e) (x₀ : Sec q V) (x : Fin m → Sec q V) :
    (s.map (homOfLE (Fin.le_last (e (Fin.last m))))).hom.φ (Λ.form x₀ x (he.functor ⋙ s)) =
      lv Λ s (e (Fin.last m)) x₀ * ∏ k : Fin m, (lv Λ s (e k.succ) (x k) - lv Λ s (e k.castSucc) (x k)) := by sorry
