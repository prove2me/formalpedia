-- Prove2me | Theorems.hex_70.hex_f2.Thm_GlobalTheory_ThetaSchrCont_exists_clm_hasSum
-- name    : GlobalTheory.ThetaSchrCont.exists_clm_hasSum
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-05T20:58:53.627855+00:00
-- url     : https://prove2.me/theorems/70f2d93b-74c8-552e-a73c-cfef45fa4a95
-- title:
--   Theta Schr Cont: exists clm has Sum
-- statement:
--   The Theta Schr Cont construction uses the exists clm has Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsFinOfRest.lean#L109-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsFinOfRest.lean#L109-L137

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_7c.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdmittedFormEqAdelicThetaDistribution
import Definitions.hex_48.hex_39.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFinOfRest
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.ThetaSchrCont
open GlobalTheory.HeisSchA GlobalTheory.Published.Metaplectic
open scoped Matrix
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]

theorem GlobalTheory.ThetaSchrCont.exists_clm_hasSum : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
    {n d : ℕ} {X : Spc F E n} {W : Spc F E d} (M : Model σ X W) (ψ : AddChar (AF F) ℂ), IsStd ψ →
    ∀ (u : Matrix (Fin n) (Fin d) (AE F E)) (f : SInf F (Fin n × Fin d)) (r : (Fin n × Fin d → AF F) → ℂ),
    Rest (evI F) (⇑f) r → f ≠ 0 → ∃ T : SInf F (Fin n × Fin d) →L[ℂ] ℂ, ∀ g : SInf F (Fin n × Fin d),
      HasSum (fun ξ : Fin n × Fin d → F => M.co.rho ψ u (tens (evI F) (⇑g) r) (fun i => algebraMap F (AF F) (ξ i))) (T g) := by sorry
