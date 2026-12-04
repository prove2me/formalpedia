-- Prove2me | Theorems.hex_b2.hex_cc.Thm_GlobalTheory_CoupledLaw_joinCol_source
-- name    : GlobalTheory.CoupledLaw.joinCol_source
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T14:41:02.989489+00:00
-- url     : https://prove2.me/theorems/b2cc47c7-d555-51dd-a346-735032948989
-- title:
--   Coupled Law: join Col source
-- statement:
--   The Coupled Law construction uses the join Col source property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/FirstCoupledKernelEquivariantCosets.lean#L26-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/FirstCoupledKernelEquivariantCosets.lean#L26-L54

import Mathlib
import Definitions.hex_ab.hex_34.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_KerIsTerm
import Definitions.hex_f9.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CongruenceLevelEqDepthSucc
import Definitions.hex_c1.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SmulCompSmul
import Definitions.hex_c6.hex_48.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CharacterArgumentFirstParabolicShift
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_1e.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FirstCoupledKernelEquivariantCosets
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.TopStep GlobalTheory.TopLaw
noncomputable section
open GlobalTheory GlobalTheory.CoupledLaw
variable {E : Type} [Field E] {n' c' n c : ℕ}

theorem GlobalTheory.CoupledLaw.joinCol_source (hc : c' = 1) (r : Sp E (n' + c') ≃ₗ[E] Sp E (n' + c')) (g : Sp E n' ≃ₗ[E] Sp E n')
    (hr : Loc.R1cond E n' c' r) (h : ∀ x, r (Loc.inX E n' c' x) = Loc.inX E n' c' (g x)) (x : HomE E n' n) (y : Sp E n) :
    joinCol (c' := c') (c := c) (x ∘ₗ g.toLinearMap) y = joinCol x y ∘ₗ r.toLinearMap ∧ Loc.n1Arg r = 0 := by sorry
