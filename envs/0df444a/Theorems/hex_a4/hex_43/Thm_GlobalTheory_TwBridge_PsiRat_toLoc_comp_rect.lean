-- Prove2me | Theorems.hex_a4.hex_43.Thm_GlobalTheory_TwBridge_PsiRat_toLoc_comp_rect
-- name    : GlobalTheory.TwBridge.PsiRat.toLoc_comp_rect
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:44:48.321741+00:00
-- url     : https://prove2.me/theorems/a443e6e1-24ae-55ba-ab4c-f537a896ac1f
-- title:
--   Psi Rat: to Loc comp rect
-- statement:
--   The Psi Rat construction uses the to Loc comp rect property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/PenultimateStepPsiRationalRepEqColumnsDatum.lean#L107-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/PenultimateStepPsiRationalRepEqColumnsDatum.lean#L107-L116

import Mathlib
import Definitions.hex_3b.hex_86.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EntryAgree
import Definitions.hex_48.hex_11.Def_Formalism_LocalToGlobal_Columns_ChainTw
import Definitions.hex_0a.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ResiduesOfCompletionAtPrimeWithUniformizer
import Definitions.hex_38.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PsiDatumAgreeColumnDatumAtTypePrime
import Definitions.hex_cb.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ToLocEqMapToMatrix
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_5b.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntegralPeriodicCompactSupportEqFiniteSum
import Definitions.hex_99.hex_05.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsValuationEqZpow
import Definitions.hex_29.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PenultimateStepPsiRationalRepEqColumnsDatum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.TwBridge GlobalTheory.SymBridge
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.TwBridge GlobalTheory.TwBridge.PsiRat

theorem GlobalTheory.TwBridge.PsiRat.toLoc_comp_rect {E k : Type} [Field E] [Field k] (ι : E →+* k) {A B C : Type} [Fintype B] [DecidableEq B]
    {a b c : ℕ} (eA : A ≃ Fin a) (eB : B ≃ Fin b) (eC : C ≃ Fin c) (x : (Fin b → E) →ₗ[E] (Fin a → E))
    (y : (Fin c → E) →ₗ[E] (Fin b → E)) :
    toLoc ι eA eB x * toLoc ι eB eC y = toLoc ι eA eC (x ∘ₗ y) := by sorry
