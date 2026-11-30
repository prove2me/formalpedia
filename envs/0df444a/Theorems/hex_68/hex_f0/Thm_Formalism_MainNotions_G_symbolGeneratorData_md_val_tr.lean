-- Prove2me | Theorems.hex_68.hex_f0.Thm_Formalism_MainNotions_G_symbolGeneratorData_md_val_tr
-- name    : Formalism.MainNotions.G.symbolGeneratorData.md_val_tr
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:36:59.629638+00:00
-- url     : https://prove2.me/theorems/68f0e8ea-3c25-5f94-9e8e-ba0c6d173b1f
-- title:
--   symbol Generator Data: md val tr
-- statement:
--   The symbol Generator Data construction uses the md val tr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/MdWeightMapDomain.lean#L130-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/MdWeightMapDomain.lean#L130-L134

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

theorem Formalism.MainNotions.G.symbolGeneratorData.md_val_tr {n : ℕ} [NeZero n] (S' : Set ℤ) (S : Set (Fin (Mj F j))) (hS : ∀ i, eL F j i ∈ S' ↔ i ∈ S)
    (A0 : MvPolynomial (Fin (Mj F j) × Fin n) O) :
    valS LZ S' (rename (fun v : Fin (Mj F j) × Fin n => (eL F j v.1, v.2)) A0) = valS (LLs F j).toLetters S A0 := by sorry
