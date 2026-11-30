-- Prove2me | Theorems.hex_84.hex_f5.Thm_GlobalTheory_Ker_LevCong_exists_idem
-- name    : GlobalTheory.Ker.LevCong.exists_idem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:45:39.967954+00:00
-- url     : https://prove2.me/theorems/84f521db-12f2-505e-ba94-a7c9937d0874
-- title:
--   Lev Cong: exists idem
-- statement:
--   The Lev Cong construction uses the exists idem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/RowsCongrOfTrivialAtLevel.lean#L365-L404
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/RowsCongrOfTrivialAtLevel.lean#L365-L404

import Mathlib
import Definitions.hex_5b.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsWeakOfDatum
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_b8.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_CompletedTensorLatticeStrongApproxOpenCompact
import Definitions.hex_11.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsDenominatorPrimesPrescribed
import Definitions.hex_9c.hex_63.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_OneEqSumPlaceIdempotentsOverTwoAddTwoMul
import Definitions.hex_c5.hex_85.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RowsCongrOfTrivialAtLevel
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
variable {D : D7}

theorem GlobalTheory.Ker.LevCong.exists_idem (I : Ideal (𝓞 D.host.F)) (hI : I ≠ ⊥) : ∃ α ∈ intAf D.host.F,
    (∀ v : HeightOneSpectrum (𝓞 D.host.F), I ≤ v.asIdeal → evalV D.host.F v α = 1) ∧
    ∀ (V : HSp D) (J : Ideal (𝓞 D.host.F)) (g : GA D V), J ≤ I → TrivAt V J g →
      (pairA D.host.F 0 α ⊗ₜ[D.host.F] (1 : D.host.E) : Formalism.L2.Theta.AE D) • mt V g =
        (pairA D.host.F 0 α ⊗ₜ[D.host.F] (1 : D.host.E) : Formalism.L2.Theta.AE D) • 1 := by sorry
