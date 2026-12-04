-- Prove2me | Theorems.hex_69.hex_5a.Thm_GlobalTheory_Ker_LevCong_exists_smul_mem
-- name    : GlobalTheory.Ker.LevCong.exists_smul_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:16:16.789743+00:00
-- url     : https://prove2.me/theorems/695adecd-1432-5295-8068-d1a54ba20eab
-- title:
--   Lev Cong: exists smul mem
-- statement:
--   The Lev Cong construction uses the exists smul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/RowsCongrOfTrivialAtLevel.lean#L236-L272
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/RowsCongrOfTrivialAtLevel.lean#L236-L272

import Mathlib
import Definitions.hex_5b.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsWeakOfDatum
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_b8.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_CompletedTensorLatticeStrongApproxOpenCompact
import Definitions.hex_11.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsDenominatorPrimesPrescribed
import Definitions.hex_9c.hex_63.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_OneEqSumPlaceIdempotentsOverTwoAddTwoMul
import Definitions.hex_c5.hex_85.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RowsCongrOfTrivialAtLevel
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_c8.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_exists_smul_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker
open GlobalTheory.SW hiding Level
open GlobalTheory.Dict (hx pv)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open scoped TensorProduct ComplexConjugate Real Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Ker GlobalTheory.Ker.LevCong
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {r : ℕ}

theorem GlobalTheory.Ker.LevCong.exists_smul_mem (I : Ideal (𝓞 F)) {α : Af F}
    (hα : ∀ v : HeightOneSpectrum (𝓞 F), I ≤ v.asIdeal → evalV F v α = 1)
    {N : Lt E r} (hfg : N.FG) (hsp : Submodule.span E (N : Set (Fin r → E)) = ⊤) {x : Fin r → E}
    (hx : (fun i => α ⊗ₜ[F] x i) ∈ latHat F E (N : Set _)) :
    ∃ s : 𝓞 F, Ideal.span {s} ⊔ I = ⊤ ∧ algebraMap (𝓞 F) (𝓞 E) s • x ∈ N := by sorry
