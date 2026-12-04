-- Prove2me | Theorems.hex_a1.hex_ee.Thm_Formalism_L2_KerInert_Ent_first_kernel_product_factor
-- name    : Formalism.L2.KerInert.Ent.first_kernel_product_factor
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T01:14:14.45843+00:00
-- url     : https://prove2.me/theorems/a1ee1ab9-75ee-5dc4-a9c7-fb0251ca45b0
-- title:
--   Ent: first kernel product factor
-- statement:
--   The Ent construction uses the first kernel product factor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/AdmissibleThirdOfSecondEleventh.lean#L175-L217
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/AdmissibleThirdOfSecondEleventh.lean#L175-L217

import Definitions.hex_fe.hex_db.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementLoc
import Definitions.hex_55.hex_71.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_RestEntOf
import Definitions.hex_ce.hex_1c.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_AdmissibleThirdOfSecondEleventh
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf Formalism.L2.PairingIndexBounds.PowerSeriesNecessity Finset
attribute [local instance] Formalism.L2.G.Pend.wittFractionAlgebraCp
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.Ent
variable {p : ℕ} [Fact p.Prime]
variable (X : Sys p) (be : MvPowerSeries (Fin 2) (K0 p))

theorem Formalism.L2.KerInert.Ent.first_kernel_product_factor (j : ℕ) {Th : MvPowerSeries (X.EA j ⊕ X.EA j) ℂ_[p]}
    (hK : ExtensionGeneratorCondition p ℂ_[p] (Formalism.L2.G.Pend.OcC p) be Th) :
    ∃ U1 : MvPowerSeries (X.EA j ⊕ X.EA j) ℂ_[p], IntR (Formalism.L2.G.Pend.OcC p) (inParamK p ℂ_[p] U1) ∧
      Th = (∏ v, FC X be j v) * U1 := by sorry
