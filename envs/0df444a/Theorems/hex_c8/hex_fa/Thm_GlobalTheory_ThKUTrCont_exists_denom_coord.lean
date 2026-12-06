-- Prove2me | Theorems.hex_c8.hex_fa.Thm_GlobalTheory_ThKUTrCont_exists_denom_coord
-- name    : GlobalTheory.ThKUTrCont.exists_denom_coord
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:16:51.130666+00:00
-- url     : https://prove2.me/theorems/c8fab4a7-8e1b-5c4c-9cab-b8b701133341
-- title:
--   Th KUTr Cont: exists denom coord
-- statement:
--   The Th KUTr Cont construction uses the exists denom coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeUnitaryNormalForm.lean#L45-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeUnitaryNormalForm.lean#L45-L66

import Mathlib
import Definitions.hex_51.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CombineApply
import Definitions.hex_11.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeUnitaryNormalForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped Matrix TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ThKUTrCont
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
open Formalism.MainNotions.S

theorem GlobalTheory.ThKUTrCont.exists_denom_coord {n : ℕ} (L : Submodule (𝓞 E) (Fin n → E)) (hfg : L.FG) :
    ∃ D : ℕ, 1 ≤ D ∧ ∀ z ∈ lamAf (F := F) L, ∀ i, (D : E ⊗[F] Formalism.MainNotions.S.Af F) * z i ∈ IntAf F E := by sorry
