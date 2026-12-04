-- Prove2me | Theorems.hex_8c.hex_52.Thm_UpperTheory_V_Loc_PstExact_exact_line
-- name    : UpperTheory.V.Loc.PstExact.exact_line
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T08:12:37.568586+00:00
-- url     : https://prove2.me/theorems/8c520649-2b8b-5254-9e94-11419fbb0d6f
-- title:
--   Pst Exact: exact line
-- statement:
--   The Pst Exact construction uses the exact line property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/PstExact.lean#L207-L220
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/PstExact.lean#L207-L220

import Definitions.hex_57.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalGaloisRepInducedMatches
import Definitions.hex_c8.hex_26.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DpstRankLeDimension
import Definitions.hex_f9.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamRepresentationTensorComparison
import Definitions.hex_04.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PadicHodgePropertiesConjInvariant
import Definitions.hex_30.hex_1f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_PstExact
import Theorems.hex_d9.hex_11.Thm_Formalism_MainNotions_N_K_Norm_IsConjM_comp
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial GlobalTheory.Pst
  GlobalTheory.WeilDeligne TensorProduct Module GlobalTheory.Pst.DpstMap GlobalTheory.Pst.DmapNonzero
open UpperTheory UpperTheory.V UpperTheory.V.Loc UpperTheory.V.Loc.PstExact
variable {Γ k : Type} [Group Γ] [Field k] {n : ℕ}

theorem UpperTheory.V.Loc.PstExact.exact_line : Function.Injective ((LinearMap.single k (fun _ : Fin (n + 1) => k) 0).comp
      (LinearMap.proj (0 : Fin 1) : (Fin 1 → k) →ₗ[k] k)) ∧
    Function.Exact ((LinearMap.single k (fun _ : Fin (n + 1) => k) 0).comp
      (LinearMap.proj (0 : Fin 1) : (Fin 1 → k) →ₗ[k] k)) (LinearMap.funLeft k k (Fin.succ : Fin n → Fin (n + 1))) := by sorry
