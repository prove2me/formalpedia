-- Prove2me | Theorems.hex_ca.hex_d3.Thm_GlobalTheory_TwTopLaw_det_eq_of_blk
-- name    : GlobalTheory.TwTopLaw.det_eq_of_blk
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T18:05:17.835466+00:00
-- url     : https://prove2.me/theorems/cad33e3a-6138-5556-a703-e502954240a4
-- title:
--   Tw Top Law: det eq of blk
-- statement:
--   The Tw Top Law construction uses the det eq of blk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TopLevelDatumTransformAtTwistPrimeUnderLevels.lean#L58-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TopLevelDatumTransformAtTwistPrimeUnderLevels.lean#L58-L102

import Mathlib
import Definitions.hex_68.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_XiTopEqProd
import Definitions.hex_ae.hex_09.Def_Formalism_LocalToGlobal_Columns_XtPhiTopGCongr
import Definitions.hex_f5.hex_f3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_TopLawQ
import Definitions.hex_1a.hex_08.Def_Formalism_LocalToGlobal_Columns_ChainTopLawTw
import Definitions.hex_e5.hex_79.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TopLevelDatumTransformAtTwistPrimeUnderLevels
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.MainNotions Formalism.L2.Ker GlobalTheory.TwU GlobalTheory.TwV GlobalTheory.TwTop
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.TwTopLaw
open Matrix
variable {E : Type} [Field E]

theorem GlobalTheory.TwTopLaw.det_eq_of_blk {N : ℕ} (hN : 1 ≤ N) (G : Sp E N ≃ₗ[E] Sp E N) (J : Sp E ((N - 1) + 0) ≃ₗ[E] Sp E ((N - 1) + 0))
    (h1 : prXpG E N ∘ₗ G.toLinearMap = J.toLinearMap ∘ₗ prXpG E N)
    (h2 : atNL E N (N - 1) ∘ₗ G.toLinearMap = atNL E N (N - 1)) :
    (LinearEquiv.det G : E) = (LinearEquiv.det J : E) := by sorry
