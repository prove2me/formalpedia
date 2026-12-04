-- Prove2me | Theorems.hex_d2.hex_f2.Thm_Formalism_L2_SG_Pf_LocF_weil_bruhat
-- name    : Formalism.L2.SG.Pf.LocF.weil_bruhat
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:01:26.063702+00:00
-- url     : https://prove2.me/theorems/d2f27766-aafe-5f34-9f7b-54ecea532259
-- title:
--   Loc F: weil bruhat
-- statement:
--   The Loc F construction uses the weil bruhat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/LocalL2AllOfDictionary.lean#L16-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/LocalL2AllOfDictionary.lean#L16-L30

import Mathlib
import Definitions.hex_c1.hex_ae.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocFactorCR
import Definitions.hex_d5.hex_bf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocalL2AllOfDictionary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocWSOf Formalism.L2.SG.Pf.Choice
open scoped InnerProductSpace ENNReal
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LocF
variable {G : Type} [Group G] [MeasurableSpace G]

theorem Formalism.L2.SG.Pf.LocF.weil_bruhat [MeasurableMul G] {μG μS ν : Measure G} (K : Set G) (hK : μS Kᶜ = 0)
    (hW : ∀ F : G → ℝ≥0∞, Measurable F → ∫⁻ x, F x ∂μG = ∫⁻ x, ∫⁻ s, F (s * x) ∂μS ∂ν)
    {β : G → ℝ≥0∞} (hβm : Measurable β) (hβ1 : ∀ x, ∫⁻ s, β (s * x) ∂μS = 1)
    (F : G → ℝ≥0∞) (hF : Measurable F) (hinv : ∀ s ∈ K, ∀ x, F (s * x) = F x) :
    ∫⁻ x, F x ∂ν = ∫⁻ x, F x * β x ∂μG := by sorry
