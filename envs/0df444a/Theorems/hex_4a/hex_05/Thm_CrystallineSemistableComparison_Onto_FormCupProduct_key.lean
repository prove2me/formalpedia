-- Prove2me | Theorems.hex_4a.hex_05.Thm_CrystallineSemistableComparison_Onto_FormCupProduct_key
-- name    : CrystallineSemistableComparison.Onto.FormCupProduct.key
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T11:18:12.465153+00:00
-- url     : https://prove2.me/theorems/4a05e5fb-57e9-4946-a7e3-02714d6a3a13
-- title:
--   Form Cup Product: key
-- statement:
--   The Form Cup Product construction uses the key property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/RelativeLiftCosieves/FormCup.lean#L85-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/RelativeLiftCosieves/FormCup.lean#L85-L120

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

theorem CrystallineSemistableComparison.Onto.FormCupProduct.key (Λ : Lifts q V) {a a' : ℕ} (g₀ h₀ : Sec q V) (g : Fin a → Sec q V) (h : Fin a' → Sec q V)
    (s : ComposableArrows (inU q V).FullSubcategory (a + a')) :
    (s.map (homOfLE (Fin.le_last (CH.front (rfl : a + a' = a + a') (Fin.last a))))).hom.φ
        (Λ.form g₀ g ((CH.front_mono (rfl : a + a' = a + a')).functor ⋙ s)) *
      (s.map (homOfLE (Fin.le_last (CH.back (rfl : a + a' = a + a') (Fin.last a'))))).hom.φ
        (Λ.form h₀ h ((CH.back_mono (rfl : a + a' = a + a')).functor ⋙ s)) -
      Λ.form (g₀ * h₀) (Fin.append g h) s ∈ (s.obj (Fin.last (a + a'))).obj.pdPow (a + a' + 1) := by sorry
