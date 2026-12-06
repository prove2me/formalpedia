-- Prove2me | Theorems.hex_ba.hex_52.Thm_GlobalTheory_Chain_IoLift_ItNe_exists_ne_zero_inclK
-- name    : GlobalTheory.Chain.IoLift.ItNe.exists_ne_zero_inclK
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T06:24:11.379996+00:00
-- url     : https://prove2.me/theorems/ba523305-13aa-56a8-8ea4-37fec48cace8
-- title:
--   It Ne: exists ne zero incl K
-- statement:
--   The It Ne construction uses the exists ne zero incl K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsRealIntertwinerNeZeroKFiniteTensor.lean#L17-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsRealIntertwinerNeZeroKFiniteTensor.lean#L17-L79

import Mathlib
import Definitions.hex_75.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteSupport
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_8a.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SobolevFormEqZeroOnSmoothOfKFiniteDiscreteSeries
import Definitions.hex_27.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DiscreteSeriesPureInnerProductsTensorProduct
import Definitions.hex_b2.hex_79.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InclTprodUpdate
import Definitions.hex_01.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsRealIntertwinerNeZeroKFiniteTensor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Chain GlobalTheory.Chain.IoLift GlobalTheory.Chain.IoLift.ItNe
open GlobalTheory.Chain.RealIt
open scoped TensorProduct InnerProductSpace

theorem GlobalTheory.Chain.IoLift.ItNe.exists_ne_zero_inclK : GlobalTheory.Published.HarishChandraModules → ∀ (D : D7) (V W : HSp D) (S S' : D.what₂.Tau → SPar) (M : DSModel V S) (M' : DSModel W S') (θ : InfFam D) (ω : GA D V × GA D W →* Module.End ℂ (WO V W → ℂ)) (pt : PolF D W.rank V.rank → (WO V W → ℂ)) (It : PolF D W.rank V.rank →ₗ[ℂ] SmT M' →ₗ[ℂ] SmT M), IsItW θ M M' ω pt It → ∀ h' : GlobalTheory.Chain.IoLift.KSm M', ∃ φ y, It φ (GlobalTheory.Chain.IoLift.inclK h' y) ≠ 0 := by sorry
