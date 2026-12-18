-- Prove2me | Theorems.hex_4d.hex_1a.Thm_GlobalTheory_EisRuleProof_isHolForm_mul
-- name    : GlobalTheory.EisRuleProof.isHolForm_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T13:29:07.906993+00:00
-- url     : https://prove2.me/theorems/4d1a4993-135f-58fd-b264-afc0752a7eb1
-- title:
--   Eis Rule Proof: is Hol Form mul
-- statement:
--   The Eis Rule Proof construction uses the is Hol Form mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EisensteinRuleOfQExpansion.lean#L34-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EisensteinRuleOfQExpansion.lean#L34-L38

import Mathlib
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_a4.hex_a4.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ZetaValueIdeals
import Definitions.hex_18.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusPointPermutationSignStatement
import Definitions.hex_bd.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantNonzeroDifferentialsStatement
import Definitions.hex_ab.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolydiscCmUniformizationStatement
import Definitions.hex_26.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinRuleOfQExpansion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
  IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.RealMult GlobalTheory.CMVal GlobalTheory.LatVal GlobalTheory.LatJet
open GlobalTheory.IndefiniteRowSideFullHecke.ClassZetaValuationBounds (IsClassZetaVals)
open GlobalTheory.IndefiniteRowSideFullHecke.DefiningCoordinates (IsDefSum polydisc defCoord cWt)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.EisRuleProof

theorem GlobalTheory.EisRuleProof.isHolForm_mul {F : Type} [Field F] [NumberField F] {𝔞 𝔟 : FracId F} {k : ℕ}
    {g : ((F →+* ℝ) → ℂ) → ℂ} (h : IsHolForm 𝔞 𝔟 k g) (K : ℂ) : IsHolForm 𝔞 𝔟 k (fun z ↦ K * g z) := by sorry
