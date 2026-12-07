-- Prove2me | Theorems.hex_62.hex_cf.Thm_UpperTheory_Dv_LagrForm_schr_zero_pureA
-- name    : UpperTheory.Dv.LagrForm.schr_zero_pureA
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-05T23:13:08.717826+00:00
-- url     : https://prove2.me/theorems/62cf919a-84e2-57ad-b324-d008d3417e31
-- title:
--   Lagr Form: schr zero pure A
-- statement:
--   The Lagr Form construction uses the schr zero pure A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/LagrForm.lean#L91-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/LagrForm.lean#L91-L103

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_19.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowerUnipotentRealisedOnAdelicSchwartz
import Definitions.hex_17.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRealisedOnAdelicSchwartzWeylFourier
import Definitions.hex_5d.hex_9f.Def_Development_AutomorphicArithmetic_LocalEmbeddings_LagrForm
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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

theorem UpperTheory.Dv.LagrForm.schr_zero_pureA (ψ : AddChar (AF F) ℂ) (hψ : IsStd ψ) (u : ι → (κ → F) × (κ → F))
    (hu : LinearIndependent F (fun j => (u j).1))
    {g : (κ → FiniteAdeleRing (𝓞 F) F) → ℂ} (hg : g ∈ SB (κ → FiniteAdeleRing (𝓞 F) F)) :
    ∃ g' ∈ SB (ι → FiniteAdeleRing (𝓞 F) F), ∃ T : SInf F κ →L[ℂ] SInf F ι,
      ∀ f : SInf F κ, (fun x : ι → AF F => schr ψ (∑ j, x j • ((fun k => algebraMap F (AF F) ((u j).1 k)),
        (fun k => algebraMap F (AF F) ((u j).2 k)))) (pureA F f g) 0) = pureA F (T f) g' := by sorry
