-- Prove2me | Theorems.hex_7e.hex_89.Thm_GlobalTheory_Ker_DCos_exists_idem
-- name    : GlobalTheory.Ker.DCos.exists_idem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:45:30.741339+00:00
-- url     : https://prove2.me/theorems/7e89c0ae-c886-541b-9c89-302e1f33d45f
-- title:
--   DCos: exists idem
-- statement:
--   The DCos construction uses the exists idem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/ExistsDvdCoprimeMulPow.lean#L52-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/ExistsDvdCoprimeMulPow.lean#L52-L86

import Mathlib
import Definitions.hex_5b.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsWeakOfDatum
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_99.hex_71.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsDvdCoprimeMulPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker
open GlobalTheory.SW hiding Level
open GlobalTheory.Dict (hx pv)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open scoped TensorProduct ComplexConjugate Real Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Ker GlobalTheory.Ker.DCos

theorem GlobalTheory.Ker.DCos.exists_idem (F : Type) [Field F] [NumberField F] (M : ℕ) (hM : 0 < M) :
    ∃ P : Finset (HeightOneSpectrum (𝓞 F)), (∀ v ∈ P, (M : 𝓞 F) ∈ v.asIdeal) ∧
      ∃ β ∈ intAf F, ∑ v ∈ P, singleV F v 1 + β * M = 1 ∧ (∑ v ∈ P, singleV F v 1) * β = 0 := by sorry
