-- Prove2me | Theorems.hex_7d.hex_06.Thm_GlobalTheory_SeeSawComm_integrableOn_mul_star
-- name    : GlobalTheory.SeeSawComm.integrableOn_mul_star
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-09T00:33:34.121368+00:00
-- url     : https://prove2.me/theorems/7d0669e2-a681-59bb-a3ad-e39ddac6b753
-- title:
--   See Saw Comm: integrable On mul star
-- statement:
--   The See Saw Comm construction uses the integrable On mul star property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/WeilActionsBiThetaTwoVariablesCommute.lean#L24-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/WeilActionsBiThetaTwoVariablesCommute.lean#L24-L30

import Mathlib
import Definitions.hex_37.hex_53.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ValLast
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_f7.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsBiThetaIffJoin
import Definitions.hex_e9.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilOperatorCommutesSuperpositionSlicesSourceStatement
import Definitions.hex_db.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilDatumPreservesThetaFundamentalDomainPairing
import Definitions.hex_de.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_EqZeroOfOrthogonalAllThetaFunctions
import Definitions.hex_5d.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsJointlySmoothBiThetaWeilRepSecondVariableStatement
import Definitions.hex_d4.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_CovolOneIntegralAdd
import Definitions.hex_f0.hex_19.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EqZeroOfLintegralEqZero
import Definitions.hex_19.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilActionsBiThetaTwoVariablesCommute
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.SeeSaw
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.SeeSawComm
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ}

theorem GlobalTheory.SeeSawComm.integrableOn_mul_star {X : Type} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} {𝓕 : Set X} (h𝓕 : μ 𝓕 ≠ ⊤) {f g : X → ℂ} (hf : Continuous f) (hg : Continuous g)
    {M N : ℝ} (hM : ∀ x, ‖f x‖ ≤ M) (hN : ∀ x, ‖g x‖ ≤ N) : IntegrableOn (fun x => f x * star (g x)) 𝓕 μ := by sorry
