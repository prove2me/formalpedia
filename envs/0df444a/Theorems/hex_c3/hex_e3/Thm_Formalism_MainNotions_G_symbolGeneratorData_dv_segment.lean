-- Prove2me | Theorems.hex_c3.hex_e3.Thm_Formalism_MainNotions_G_symbolGeneratorData_dv_segment
-- name    : Formalism.MainNotions.G.symbolGeneratorData.dv_segment
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T12:38:16.284326+00:00
-- url     : https://prove2.me/theorems/c3e3b33e-e05b-53b4-a452-a0bb0e6cc9fe
-- title:
--   symbol Generator Data: dv segment
-- statement:
--   The symbol Generator Data construction uses the dv segment property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/DvDegOtherMono.lean#L418-L555
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/DvDegOtherMono.lean#L418-L555

import Definitions.hex_65.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_GeneratorImageIsSymbol
import Definitions.hex_16.hex_db.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_DvDegOtherMono
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.symbolGeneratorData
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders
variable {n' r : ℕ} [NeZero n'] {F : Frames n' r} {L₁ N₁ : ℕ}
variable {O : Type} [CommRing O] {K : ℕ}
variable [IsDomain O] [NeZero r] [NeZero K]

theorem Formalism.MainNotions.G.symbolGeneratorData.dv_segment (hE : FieldMultidegreeDivisibility) (hV : F.Valid L₁ N₁) (hn : Even n') (hr : 1 ≤ r) (j : ℤ) (m1 m2 ms : ℕ)
    (hms : (F.letters j).card * m1 + m2 ≤ ms) (dd : ℤ → ℕ)
    (d' d'' : Fin (Mj F j) → ℕ) (A : MvPolynomial (Fin (Mj F j) × Fin r) O)
    (G : MvPolynomial (Fin (Mj F j) × Fin K) O) (Mx : Fin (Mj F j) → ℤ)
    (hA : A ∈ Pol O r d') (hG : G ∈ Pol O K d'') (hW : ∀ i, F.IsW j (eL F j i) → d'' i = 0)
    (hC : CondM F j (ms : ℤ) A G Mx) (hdd : ∀ a, d' a ≤ dd (eL F j a))
    (hval : ∀ i, ¬ F.IsW j (eL F j i) →
      ((((∑ y ∈ (F.letters j).filter (fun y => Even y ∧ y < eL F j i ∧ ∀ l < r, y ≠ Arow F (eL F j i) l), dd y : ℕ) : ℤ)
        + (ms : ℤ) : ℤ) : WithTop ℤ) ≤ valS (LLs F j).toLetters {y | y < i} A) :
    ∃ P' ∈ MGen0 F j O K,
      plnm F j O K (rename (plVar (K := K)) A * rename (tanVar (r := r)) G) = Dv F j O K m1 m2 * P' := by sorry
