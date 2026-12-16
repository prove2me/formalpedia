-- Prove2me | Theorems.hex_9b.hex_e1.Thm_GlobalTheory_T_exists_isLocalHom_adicCompletion_extension_apply
-- name    : GlobalTheory.T.exists_isLocalHom_adicCompletion_extension_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T13:23:07.854921+00:00
-- url     : https://prove2.me/theorems/9be1d4f5-110b-5391-934e-4b527beb22ec
-- title:
--   T: exists is Local Hom adic Completion extension apply
-- statement:
--   The T construction uses the exists is Local Hom adic Completion extension apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsLocalHomAdicCompletionExtendStatement.lean#L17-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsLocalHomAdicCompletionExtendStatement.lean#L17-L18

import Mathlib
import Definitions.hex_b0.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsLocalHomAdicCompletionExtend
import Mathlib
import Definitions.hex_cc.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorMatch
import Definitions.hex_bb.hex_40.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PadicIntermediateFieldIntRingCompleteDvr
import Definitions.hex_a6.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsLocalHomAdicCompletionExtendStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc GlobalTheory.Poinc.Eq8 Formalism.L2.Pj
open scoped TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_isLocalHom_adicCompletion_extension_apply : ∀ (O : Type) [CommRing O] [IsLocalRing O] [IsNoetherianRing O] (V : Type) [CommRing V] [IsLocalRing V] [IsAdicComplete (maximalIdeal V) V] (ψ : O →+* V), IsLocalHom ψ → ∃ ev₀ : AdicCompletion (maximalIdeal O) O →+* V, IsLocalHom ev₀ ∧ ∀ a, ev₀ (algebraMap O _ a) = ψ a := by sorry
