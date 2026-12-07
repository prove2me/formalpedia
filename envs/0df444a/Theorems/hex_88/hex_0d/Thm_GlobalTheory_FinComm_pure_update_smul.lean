-- Prove2me | Theorems.hex_88.hex_0d.Thm_GlobalTheory_FinComm_pure_update_smul
-- name    : GlobalTheory.FinComm.pure_update_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:08:00.759492+00:00
-- url     : https://prove2.me/theorems/880d2134-6852-5ce3-9181-ae9a7af11d38
-- title:
--   Fin Comm: pure update smul
-- statement:
--   The Fin Comm construction uses the pure update smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzPreservingOperatorLocalStructure.lean#L66-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzPreservingOperatorLocalStructure.lean#L66-L71

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_1e.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepPureTensorLocalStatement
import Definitions.hex_8d.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalPointModelEvalStatement
import Definitions.hex_59.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PureTensorMemSchwartzAdelicStatement
import Definitions.hex_eb.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardCharContinuousNontrivialStatement
import Definitions.hex_34.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalSpanTranslatesOfNonzeroSchwartzStatement
import Definitions.hex_49.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepLatticeScalarActionStatement
import Definitions.hex_7b.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepScalarCharOfSignatureStatement
import Definitions.hex_83.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocPt
import Definitions.hex_20.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzPreservingOperatorLocalStructure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped Classical
open GlobalTheory GlobalTheory.FinComm
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]

theorem GlobalTheory.FinComm.pure_update_smul (f : SInf F κ) (φ : ∀ u : Pl F, (κ → Fv F u) → ℂ)
    (hφ : ∀ᶠ u in cofinite, φ u = indO u) (v : Pl F) (a : ℂ) (g : (κ → Fv F v) → ℂ) :
    pure f (Function.update φ v (a • g)) = a • pure f (Function.update φ v g) := by sorry
