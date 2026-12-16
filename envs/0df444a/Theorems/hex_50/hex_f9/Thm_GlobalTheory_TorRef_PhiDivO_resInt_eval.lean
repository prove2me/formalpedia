-- Prove2me | Theorems.hex_50.hex_f9.Thm_GlobalTheory_TorRef_PhiDivO_resInt_eval
-- name    : GlobalTheory.TorRef.PhiDivO.resInt_eval
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:33:22.80125+00:00
-- url     : https://prove2.me/theorems/50f9a1fa-0a8c-504f-a4a2-6c172c4a49a9
-- title:
--   Phi Div O: res Int eval
-- statement:
--   The Phi Div O construction uses the res Int eval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PhiDivisorOrderHolds.lean#L34-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PhiDivisorOrderHolds.lean#L34-L38

import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_cc.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LinearFormsOnConesStatement
import Definitions.hex_3d.hex_76.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegralLinearFormOnBasisStatement
import Definitions.hex_d3.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LinearFormRealCombinationStatement
import Definitions.hex_56.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FreeAndRankBoundIntegersStatement
import Definitions.hex_f4.hex_71.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PhiDivisorOrderHolds
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
open GlobalTheory GlobalTheory.TorRef GlobalTheory.TorRef.PhiDivO
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.TorRef.PhiDivO.resInt_eval (φs : InvFun ℤ) (X : Type) [AddCommGroup X] [Module (𝓞 E) X] [Module.Finite (𝓞 E) X]
    [Module.Finite ℤ X] (B : X → X → ℝ) : (resInt (𝓞 E) φs).eval X B = φs.eval X B := by sorry
