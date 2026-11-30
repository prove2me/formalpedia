-- Prove2me | Theorems.hex_67.hex_df.Thm_GlobalTheory_Ker_LevCong_tmul_mem_of_mov
-- name    : GlobalTheory.Ker.LevCong.tmul_mem_of_mov
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:16:29.029976+00:00
-- url     : https://prove2.me/theorems/67dfdeab-67b8-52bb-b824-31d8089ef1a5
-- title:
--   Lev Cong: tmul mem of mov
-- statement:
--   The Lev Cong construction uses the tmul mem of mov property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/RowsCongrOfTrivialAtLevel.lean#L276-L291
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/RowsCongrOfTrivialAtLevel.lean#L276-L291

import Mathlib
import Definitions.hex_5b.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsWeakOfDatum
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_b8.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_CompletedTensorLatticeStrongApproxOpenCompact
import Definitions.hex_11.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsDenominatorPrimesPrescribed
import Definitions.hex_9c.hex_63.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_OneEqSumPlaceIdempotentsOverTwoAddTwoMul
import Definitions.hex_c5.hex_85.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RowsCongrOfTrivialAtLevel
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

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
omit [NumberField E]

theorem GlobalTheory.Ker.LevCong.tmul_mem_of_mov {m : Matrix (Fin r) (Fin r) (Af F ⊗[F] E)} {L L' : Set (Fin r → E)}
    (hm : ∀ u, u ∈ latHat F E L' ↔ ∃ u₀ ∈ latHat F E L, u = m *ᵥ u₀) {α : Af F} (hα : α ∈ intAf F)
    (h1 : (α ⊗ₜ[F] (1 : E)) • m = (α ⊗ₜ[F] (1 : E)) • (1 : Matrix (Fin r) (Fin r) (Af F ⊗[F] E)))
    {v : Fin r → E} (hv : v ∈ L') : (fun i => α ⊗ₜ[F] v i) ∈ latHat F E L := by sorry
