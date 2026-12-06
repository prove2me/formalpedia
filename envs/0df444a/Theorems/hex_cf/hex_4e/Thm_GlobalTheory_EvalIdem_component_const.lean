-- Prove2me | Theorems.hex_cf.hex_4e.Thm_GlobalTheory_EvalIdem_component_const
-- name    : GlobalTheory.EvalIdem.component_const
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T01:41:51.833718+00:00
-- url     : https://prove2.me/theorems/cf4efdec-472d-5dd5-bcbb-3437eab501bf
-- title:
--   Eval Idem: component const
-- statement:
--   The Eval Idem construction uses the component const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ProductMapTensorAinfToBcrisWachInclusionConstant.lean#L63-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ProductMapTensorAinfToBcrisWachInclusionConstant.lean#L63-L76

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_c6.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowMulMemLatIff
import Definitions.hex_41.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodOfComplete
import Definitions.hex_83.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedIntegersTensorEqLetterwiseProductAinfStatement
import Definitions.hex_5b.hex_66.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ImportsBisExtra
import Definitions.hex_68.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RootOfUnityPrimeToTeichmullerLift
import Definitions.hex_9d.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ProductMapTensorAinfToBcrisWachInclusionConstant
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL
open GlobalTheory GlobalTheory.EvalIdem
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} {AI : LocAinf l P} {LL : FinExt l}
set_option maxHeartbeats 800000

theorem GlobalTheory.EvalIdem.component_const : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P), LocTied l P AI → ∀ (K : FinExt l) (s : ℕ) (LL : FinExt l), Good K s LL → ∀ (Γ : GamS P K s LL) (R : WSer Γ) (I : IoS AI R), IoW I → ∀ β : RA LL →+* ↥LL.1 ⊗[ℚ_[l]] P.R.B, IsBeta AI β → ∀ (i : ZMod (Module.finrank ℚ_[l] ↥(K0 K))) (ι : ↥LL.1 →ₐ[ℚ_[l]] P.R.BdR), (∀ c : ↥(K0 K), ι (Γ.emb i c) = algebraMap ↥(K0 K) P.R.BdR c) → ∀ o : ZMod (Module.finrank ℚ_[l] ↥(K0 K)) → ↥(OL LL), Algebra.TensorProduct.productMap ι P.ιB (β (I.io (fun j => PowerSeries.C (o j)))) = ι (o i : ↥LL.1) := by sorry
