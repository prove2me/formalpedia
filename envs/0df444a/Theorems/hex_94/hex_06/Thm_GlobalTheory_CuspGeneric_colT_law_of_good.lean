-- Prove2me | Theorems.hex_94.hex_06.Thm_GlobalTheory_CuspGeneric_colT_law_of_good
-- name    : GlobalTheory.CuspGeneric.colT_law_of_good
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T23:26:35.455134+00:00
-- url     : https://prove2.me/theorems/9406c7d3-9bf1-5c59-8736-491ec06a1a98
-- title:
--   Cusp Generic: col T law of good
-- statement:
--   The Cusp Generic construction uses the col T law of good property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ColumnWhittakerTransformKeepsLaterLaw.lean#L105-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ColumnWhittakerTransformKeepsLaterLaw.lean#L105-L115

import Definitions.hex_60.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnipotentBlockColumnIndex
import Definitions.hex_b6.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ColumnWhittakerTransformKeepsLaterLaw
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix GlobalTheory.CuspRep GlobalTheory.CuspGeneric
noncomputable section
open GlobalTheory GlobalTheory.CuspGeneric
variable {E : Type} [Field E] [NumberField E] {a : ℕ}

theorem GlobalTheory.CuspGeneric.colT_law_of_good (E : Type) [Field E] [NumberField E] (a : ℕ) (ψ : AddChar (Ad E) ℂ) (m : ℕ)
    (f : GA E a → ℂ) (hf : Good ψ (m + 1) f) (k : ℕ) (hk : m + 1 < k) (y : UnipotentBlockColumnIndex a k k → Ad E)
    (g : GA E a) : colT ψ (m + 1) f (blkU y * g) = ψ (dot (eLast a k) y) * colT ψ (m + 1) f g := by sorry
