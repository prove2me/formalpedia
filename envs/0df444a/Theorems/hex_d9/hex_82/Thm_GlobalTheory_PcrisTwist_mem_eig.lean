-- Prove2me | Theorems.hex_d9.hex_82.Thm_GlobalTheory_PcrisTwist_mem_eig
-- name    : GlobalTheory.PcrisTwist.mem_eig
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T21:43:18.669855+00:00
-- url     : https://prove2.me/theorems/d9825783-2175-5ce2-b8b6-8526acf3df65
-- title:
--   Pcris Twist: mem eig
-- statement:
--   The Pcris Twist construction uses the mem eig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TateTwistMultiplicationIntertwines.lean#L37-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TateTwistMultiplicationIntertwines.lean#L37-L39

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_2f.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CentralIdemCoeff
import Definitions.hex_c1.hex_58.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FontaineFormalismOfRegular
import Definitions.hex_5f.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgClosureTensorBcrisToBdRInjective
import Definitions.hex_23.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BcrisRegularOfTensorInj
import Definitions.hex_27.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TateTwistMultiplicationIntertwines
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module TensorProduct GlobalTheory.Pass GlobalTheory.IndefiniteRowSideFullHecke.CrystallineSubrepresentation GlobalTheory.FontCmp
open GlobalTheory.RegularRing
open GlobalTheory GlobalTheory.PcrisTwist
variable {I LL : Type} [Group I] [Field LL]

theorem GlobalTheory.PcrisTwist.mem_eig {M : Type} [AddCommGroup M] [Module LL M] (T : I → M →ₗ[LL] M) (b : I →* LLˣ) (x : M) :
    x ∈ eig T b ↔ ∀ g, T g x = ((b g : LLˣ) : LL) • x := by sorry
