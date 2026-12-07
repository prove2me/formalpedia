-- Prove2me | Theorems.hex_8c.hex_df.Thm_GlobalTheory_ThKUTrCont_exists_level_entries
-- name    : GlobalTheory.ThKUTrCont.exists_level_entries
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:17:41.050001+00:00
-- url     : https://prove2.me/theorems/8cdfa055-fba0-5dc6-80f5-ba6a2c4f4b6f
-- title:
--   Th KUTr Cont: exists level entries
-- statement:
--   The Th KUTr Cont construction uses the exists level entries property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeUnitaryNormalForm.lean#L70-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeUnitaryNormalForm.lean#L70-L94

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

theorem GlobalTheory.ThKUTrCont.exists_level_entries {n : ℕ} (L : Submodule (𝓞 E) (Fin n → E))
    (hs : Submodule.span E (L : Set (Fin n → E)) = ⊤) (hfg : L.FG) (N : ℕ) (hN : 1 ≤ N) :
    ∃ g : ℕ, 1 ≤ g ∧ ∀ y ∈ GlobalTheory.AutInhab.congSub (lamAf (F := F) L) g, ∀ i j, ∃ t ∈ IntAf F E,
      ((y : Matrix (Fin n) (Fin n) (E ⊗[F] Formalism.MainNotions.S.Af F)) - 1) i j = (N : E ⊗[F] Formalism.MainNotions.S.Af F) * t := by sorry
