-- Prove2me | Theorems.hex_53.hex_0c.Thm_GlobalTheory_LocalPair_exists_dual_equiv
-- name    : GlobalTheory.LocalPair.exists_dual_equiv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:33:59.396927+00:00
-- url     : https://prove2.me/theorems/530c177e-2a50-5121-a735-2c80e2927c53
-- title:
--   Local Pair: exists dual equiv
-- statement:
--   The Local Pair construction uses the exists dual equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LocalDualityPerfectPairFiniteModules.lean#L11-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LocalDualityPerfectPairFiniteModules.lean#L11-L36

import Mathlib
import Definitions.hex_a1.hex_89.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_VecPairApply
import Definitions.hex_bd.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalDualityFiniteDiscreteModules
import Definitions.hex_93.hex_99.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalDualityPerfectPairFiniteModules
import Theorems.hex_eb.hex_28.Thm_GlobalTheory_DualPairFormula_exists_dual_equiv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published GlobalTheory.ResSel GlobalTheory.StepTwo GlobalTheory.TwistDet GlobalTheory.NewPrime GlobalTheory.Published.PoitouTate
open GlobalTheory GlobalTheory.LocalPair

theorem GlobalTheory.LocalPair.exists_dual_equiv {n : ℕ} [NeZero n] {M : Type} [AddCommGroup M] [Module (ZMod n) M] [Finite M]
    {M' : Type} [AddCommGroup M'] [Module (ZMod n) M'] [Finite M'] (P : M →+ M' →+ ZMod n)
    (h1 : ∀ x, (∀ y, P x y = 0) → x = 0) (h2 : ∀ y, (∀ x, P x y = 0) → y = 0) :
    ∃ e : M' ≃+ TDual (ZMod n) M, ∀ y x, e y x = P x y := by sorry
