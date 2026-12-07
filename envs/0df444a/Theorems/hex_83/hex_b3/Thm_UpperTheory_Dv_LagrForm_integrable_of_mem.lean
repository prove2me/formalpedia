-- Prove2me | Theorems.hex_83.hex_b3.Thm_UpperTheory_Dv_LagrForm_integrable_of_mem
-- name    : UpperTheory.Dv.LagrForm.integrable_of_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:37:36.949564+00:00
-- url     : https://prove2.me/theorems/83b3304f-ef12-581b-b636-a2a6a5c8b0dc
-- title:
--   Lagr Form: integrable of mem
-- statement:
--   The Lagr Form construction uses the integrable of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/LagrForm.lean#L137-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/LagrForm.lean#L137-L141

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_19.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowerUnipotentRealisedOnAdelicSchwartz
import Definitions.hex_17.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRealisedOnAdelicSchwartzWeylFourier
import Definitions.hex_5d.hex_9f.Def_Development_AutomorphicArithmetic_LocalEmbeddings_LagrForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GroundTheory.Global GroundTheory.Automorphic.GJMatrix
open scoped Matrix Classical
open UpperTheory UpperTheory.Dv UpperTheory.Dv.LagrForm
variable {F : Type} [Field F] [NumberField F] {κ ι : Type} [Fintype κ] [Fintype ι]

theorem UpperTheory.Dv.LagrForm.integrable_of_mem {φ : (ι → AF F) → ℂ} (hφ : φ ∈ schA F ι)
    (μ : @Measure (ι → AF F) (borel _)) (hμ : @Measure.IsAddHaarMeasure _ _ _ (borel _) μ) : Integrable φ μ := by sorry
