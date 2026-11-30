-- Prove2me | Theorems.hex_a5.hex_59.Thm_Formalism_MainNotions_G_symbolGeneratorData_md_lam_tr
-- name    : Formalism.MainNotions.G.symbolGeneratorData.md_lam_tr
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:37:18.065024+00:00
-- url     : https://prove2.me/theorems/a559282c-c22b-5eb7-ac0e-b0ae7b0b55a8
-- title:
--   symbol Generator Data: md lam tr
-- statement:
--   The symbol Generator Data construction uses the md lam tr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/MdWeightMapDomain.lean#L136-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/MdWeightMapDomain.lean#L136-L140

import Definitions.hex_65.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_GeneratorImageIsSymbol
import Definitions.hex_4c.hex_54.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_MdWeightMapDomain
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
variable {O : Type} [CommRing O] [IsDomain O] {n' r K : ℕ} [NeZero n'] [NeZero r] [NeZero K] (F : Frames n' r) (j : ℤ)

theorem Formalism.MainNotions.G.symbolGeneratorData.md_lam_tr {n : ℕ} [NeZero n] (S' : Set ℤ) (S : Set (Fin (Mj F j))) (hS : ∀ i, eL F j i ∈ S' ↔ i ∈ S)
    (A0 : MvPolynomial (Fin (Mj F j) × Fin n) O) :
    lam1S LZ S' (rename (fun v : Fin (Mj F j) × Fin n => (eL F j v.1, v.2)) A0) = lam1S (LLs F j).toLetters S A0 := by sorry
