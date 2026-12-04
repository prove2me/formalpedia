-- Prove2me | Theorems.hex_7b.hex_74.Thm_GlobalTheory_Per_DirectSumHT_ext_comm
-- name    : GlobalTheory.Per.DirectSumHT.ext_comm
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T11:13:04.159722+00:00
-- url     : https://prove2.me/theorems/7b742ac2-df2e-58e3-b323-c3eb75fecf4d
-- title:
--   Direct Sum HT: ext comm
-- statement:
--   The Direct Sum HT construction uses the ext comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DirectSumDeRhamCrystallineJumpsAdd.lean#L54-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DirectSumDeRhamCrystallineJumpsAdd.lean#L54-L61

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_b4.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LinearIndepOnOfInvariant
import Definitions.hex_12.hex_71.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemMaxUnramifiedOfCrystallineRatio
import Definitions.hex_dc.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RatioInvariantInK0
import Definitions.hex_b7.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConcretePeriodDeRhamModuleFinrankLe
import Definitions.hex_f0.hex_38.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DirectSumDeRhamCrystallineJumpsAdd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
open GlobalTheory GlobalTheory.Per GlobalTheory.Per.DirectSumHT
variable {Qp : Type} [Field Qp] {LL : Type} [Field LL] [Algebra Qp LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
    {V' : Type} [AddCommGroup V'] [Module LL V'] [Module Qp V'] [IsScalarTower Qp LL V']

theorem GlobalTheory.Per.DirectSumHT.ext_comm {R R' : Type} [AddCommGroup R] [Module Qp R] [AddCommGroup R'] [Module Qp R']
    (f : V →ₗ[LL] V') (u : V →ₗ[LL] V) (u' : V' →ₗ[LL] V') (h : ∀ v, f (u v) = u' (f v))
    (k : R →ₗ[Qp] R') (x : V ⊗[Qp] R) :
    ext R' f (AlgebraTensorModule.map u k x) = AlgebraTensorModule.map u' k (ext R f x) := by sorry
