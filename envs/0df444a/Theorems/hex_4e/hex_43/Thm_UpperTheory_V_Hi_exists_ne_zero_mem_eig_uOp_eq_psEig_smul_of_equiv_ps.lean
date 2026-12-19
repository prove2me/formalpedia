-- Prove2me | Theorems.hex_4e.hex_43.Thm_UpperTheory_V_Hi_exists_ne_zero_mem_eig_uOp_eq_psEig_smul_of_equiv_ps
-- name    : UpperTheory.V.Hi.exists_ne_zero_mem_eig_uOp_eq_psEig_smul_of_equiv_ps
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-19T02:24:43.047916+00:00
-- url     : https://prove2.me/theorems/4e43d94d-1210-5cae-9862-dd2c8ec67b72
-- title:
--   Hi: exists ne zero mem eig u Op eq ps Eig smul of equiv ps
-- statement:
--   The Hi construction uses the exists ne zero mem eig u Op eq ps Eig smul of equiv ps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ThresholdArguments/DenseThresholdCases/OrdA.lean#L157-L245
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ThresholdArguments/DenseThresholdCases/OrdA.lean#L157-L245

import Definitions.hex_bf.hex_30.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ThresholdArguments_DenseThresholdCases_DiscreteSeriesCoefficientsCuspidal
import Definitions.hex_ab.hex_24.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_OrdA
import Definitions.hex_57.hex_01.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ThresholdArguments_DenseThresholdCases_LitAut
import Definitions.hex_f8.hex_d3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ThresholdArguments_DenseThresholdCases_OrdA
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Polynomial ValuativeRel GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocGL GlobalTheory.GalOfCusp GlobalTheory.SmGL GlobalTheory.SplitWeil UpperTheory.V.Hi
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField

theorem UpperTheory.V.Hi.exists_ne_zero_mem_eig_uOp_eq_psEig_smul_of_equiv_ps :
    _root_.GlobalTheory.Mem.LiteralAutomorphy.LiteratureRankNHypothesis → ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin n) k) V) (ω : Fin n → kˣ →* ℂˣ), Nonempty (π.Equiv (PS ω)) → ∀ c : ℕ, (∀ i, ∀ y ∈ Uc k (c + 1), ω i y = 1) → ∀ φ : (glIwa k n).T →* ℂˣ, IsInvOn φ ω → ∃ v ∈ (glIwa k n).eig π c φ, v ≠ 0 ∧ ∀ j ≤ n, (glIwa k n).uOp π (al k n j) v = psEig ω j • v := by sorry
