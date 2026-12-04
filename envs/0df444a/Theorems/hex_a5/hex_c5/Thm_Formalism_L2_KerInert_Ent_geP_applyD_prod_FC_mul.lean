-- Prove2me | Theorems.hex_a5.hex_c5.Thm_Formalism_L2_KerInert_Ent_geP_applyD_prod_FC_mul
-- name    : Formalism.L2.KerInert.Ent.geP_applyD_prod_FC_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T01:14:25.563206+00:00
-- url     : https://prove2.me/theorems/a5c53103-00a5-5f42-8bc2-1a2f883b16a6
-- title:
--   Ent: ge P apply D prod FC mul
-- statement:
--   The Ent construction uses the ge P apply D prod FC mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/AdmissibleThirdOfSecondEleventh.lean#L114-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/AdmissibleThirdOfSecondEleventh.lean#L114-L173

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

theorem Formalism.L2.KerInert.Ent.geP_applyD_prod_FC_mul (j : ℕ) (hLow : ∀ v, LowZC X be j v)
    (U1 : MvPowerSeries (X.EA j ⊕ X.EA j) ℂ_[p]) (hU1 : IntR (Formalism.L2.G.Pend.OcC p) (inParamK p ℂ_[p] U1))
    (I : X.ColCh j) :
    GeP (applyD (X.PI j I fun _ => 0) (X.ThZA ℂ_[p] j ((∏ v, FC X be j v) * U1))) := by sorry
