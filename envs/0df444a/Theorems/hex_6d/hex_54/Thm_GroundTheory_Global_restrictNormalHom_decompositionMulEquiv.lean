-- Prove2me | Theorems.hex_6d.hex_54.Thm_GroundTheory_Global_restrictNormalHom_decompositionMulEquiv
-- name    : GroundTheory.Global.restrictNormalHom_decompositionMulEquiv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:27:56.789886+00:00
-- url     : https://prove2.me/theorems/6d54cb75-b113-592c-b799-8f90c365421c
-- title:
--   Global: restrict Normal Hom decomposition Mul Equiv
-- statement:
--   The Global construction uses the restrict Normal Hom decomposition Mul Equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/Artin/ConductorInflation.lean#L123-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/Artin/ConductorInflation.lean#L123-L143

import Mathlib
import Definitions.hex_a4.hex_80.Def_GroundTheory_GlobalFields_Artin_Conductor
import Definitions.hex_fb.hex_69.Def_GroundTheory_GlobalFields_Artin_InflationTower
import Definitions.hex_53.hex_48.Def_GroundTheory_LocalFields_LowerIndexQuotient
import Definitions.hex_95.hex_b6.Def_GroundTheory_LocalFields_IntermediateField
import Definitions.hex_66.hex_43.Def_GroundTheory_GlobalFields_Artin_ConductorInflation
import Theorems.hex_7d.hex_28.Thm_GroundTheory_Global_IsArithFrobAt_restrictNormalHom

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsDedekindDomain NumberField GroundTheory.LocalField Module
open scoped GroundTheory.Global.SemiLocal Pointwise
open GroundTheory GroundTheory.Global
variable {K F L : Type*} [Field K] [NumberField K] [Field F] [NumberField F] [Field L]
  [NumberField L] [Algebra K F] [Algebra K L] [Algebra F L] [IsScalarTower K F L]
variable (v : HeightOneSpectrum (𝓞 K)) (u : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 L))
  [u.asIdeal.LiesOver v.asIdeal] [w.asIdeal.LiesOver u.asIdeal] [w.asIdeal.LiesOver v.asIdeal]
attribute [local instance] isScalarTower_adicCompletion
variable [IsGalois K F] [IsGalois K L]

theorem GroundTheory.Global.restrictNormalHom_decompositionMulEquiv (τ : MulAction.stabilizer Gal(L/K) w.asIdeal)
    (hτ : AlgEquiv.restrictNormalHom F (τ : Gal(L/K)) ∈ MulAction.stabilizer Gal(F/K) u.asIdeal) :
    AlgEquiv.restrictNormalHom (u.adicCompletion F) (decompositionMulEquiv v w τ) =
      decompositionMulEquiv v u ⟨AlgEquiv.restrictNormalHom F (τ : Gal(L/K)), hτ⟩ := by sorry
