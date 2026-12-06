-- Prove2me | Theorems.hex_4c.hex_23.Thm_GlobalTheory_ThKUTrUnit_sigR_invol
-- name    : GlobalTheory.ThKUTrUnit.sigR_invol
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:11:04.735166+00:00
-- url     : https://prove2.me/theorems/4c233a51-be93-54ef-a1c6-58c40ce11be5
-- title:
--   Th KUTr Unit: sig R invol
-- statement:
--   The Th KUTr Unit construction uses the sig R invol property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanNormalFormUnitary.lean#L47-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanNormalFormUnitary.lean#L47-L52

import Mathlib
import Definitions.hex_51.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CombineApply
import Definitions.hex_a4.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanNormalFormUnitary
import Theorems.hex_92.hex_8e.Thm_GlobalTheory_ClassParam_sigR_invol
import Theorems.hex_db.hex_9f.Thm_GlobalTheory_Doubling_sigR_invol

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
open GlobalTheory GlobalTheory.ThKUTrUnit
open Matrix

theorem GlobalTheory.ThKUTrUnit.sigR_invol {F E : Type} [Field F] [Field E] [Algebra F E] (σ : E →ₐ[F] E) (hσ : ∀ x, σ (σ x) = x)
    (R : Type) [CommRing R] [Algebra F R] (z : E ⊗[F] R) : Formalism.UG.sigR σ R (Formalism.UG.sigR σ R z) = z := by sorry
