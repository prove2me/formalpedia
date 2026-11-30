-- Prove2me | Theorems.hex_8e.hex_c2.Thm_UpperTheory_V_Z_GSp4Splitting_Low_cone_maps
-- name    : UpperTheory.V.Z.GSp4Splitting.Low.cone_maps
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T18:28:00.649763+00:00
-- url     : https://prove2.me/theorems/8ec2ca57-0607-59df-9fd4-9f6e77538520
-- title:
--   Low: cone maps
-- statement:
--   The Low construction uses the cone maps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/TraceFormula/GL4GeometricSide/LowTypeA.lean#L58-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/TraceFormula/GL4GeometricSide/LowTypeA.lean#L58-L66

import Definitions.hex_f7.hex_23.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_ConeWeightsNotSecondType
import Definitions.hex_f3.hex_33.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_TensorRelationsGL_LiftCommEAt
import Definitions.hex_bd.hex_14.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GL4GeometricSide_LowTypeA
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset PositivityTheory.RgBcC.RealD PositivityTheory.Rg.Cz
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.GSp4Splitting UpperTheory.V.Z.GSp4Splitting.Low
variable {n : ℕ}

theorem UpperTheory.V.Z.GSp4Splitting.Low.cone_maps {α : Type} (T : Finset α) (f g : α → Fin n) (hf : Set.InjOn f T) (hg : Set.InjOn g T)
    (h : ∀ p ∈ T, (∀ q ∈ T, g q ≠ f p) → ∀ q ∈ T, (∀ p ∈ T, f p ≠ g q) → f p < g q) :
    Cone (∑ p ∈ T, (ev (f p) - ev (g p))) := by sorry
