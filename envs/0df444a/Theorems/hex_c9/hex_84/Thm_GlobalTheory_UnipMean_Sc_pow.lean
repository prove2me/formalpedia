-- Prove2me | Theorems.hex_c9.hex_84.Thm_GlobalTheory_UnipMean_Sc_pow
-- name    : GlobalTheory.UnipMean.Sc.pow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T06:53:39.105149+00:00
-- url     : https://prove2.me/theorems/c9845a57-93a9-477e-8faa-3803ca62fee2
-- title:
--   Sc: pow
-- statement:
--   The Sc construction uses the pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AdjEqZeroOfSymplO.lean#L340-L343
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AdjEqZeroOfSymplO.lean#L340-L343

import Mathlib
import Definitions.hex_5e.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisOApplyZero
import Definitions.hex_e4.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsCuspFunIffConstTerm
import Definitions.hex_d4.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_CovolOneIntegralAdd
import Definitions.hex_77.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_GinfCSecondCountable
import Definitions.hex_36.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdjEqZeroOfSymplO
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.UnipMean
variable {D : D7} {V W : HSp D} {s : ℕ} {ψ : AddChar (AF D.host.F) ℂ} {χS χT : (AE D)ˣ →* Circle}
  {ω : GA D V × GA D W →* Module.End ℂ (WO V W → ℂ)}
variable {C : Mx D W.rank s} {μ : Measure (Mx D s V.rank)} {𝓐 : Set (Mx D s V.rank)} {g g' : GA D W} {c d : ℂ}

theorem GlobalTheory.UnipMean.Sc.pow (hω : IsWeilDatumO ψ V W χS χT ω) (h : Sc ψ ω C μ 𝓐 g c) (k : ℕ) : Sc ψ ω C μ 𝓐 (g ^ k) (c ^ k) := by sorry
