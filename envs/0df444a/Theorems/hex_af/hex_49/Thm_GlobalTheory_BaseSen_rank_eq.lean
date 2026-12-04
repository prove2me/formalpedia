-- Prove2me | Theorems.hex_af.hex_49.Thm_GlobalTheory_BaseSen_rank_eq
-- name    : GlobalTheory.BaseSen.rank_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T01:22:43.145133+00:00
-- url     : https://prove2.me/theorems/af49d4d7-40bf-55e1-a71e-cabe7e3d0260
-- title:
--   Base Sen: rank eq
-- statement:
--   The Base Sen construction uses the rank eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SenMultisetBaseLatticeEqJumpsMod.lean#L139-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SenMultisetBaseLatticeEqJumpsMod.lean#L139-L155

import Mathlib
import Definitions.hex_2c.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_JSmul
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_b6.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsPresOfRealD
import Definitions.hex_5a.hex_4f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LatticeMembershipByPowerSeries
import Definitions.hex_67.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GmultTransport
import Definitions.hex_e2.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NabBijectiveWindow
import Definitions.hex_1d.hex_26.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachDeltaInvariantsReductionIsLatticeStatement
import Definitions.hex_41.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GammaActionReductionStatement
import Definitions.hex_14.hex_57.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SenMultisetBaseLatticeEqJumpsMod
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps GlobalTheory.Present Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped LaurentSeries PowerSeries
open GlobalTheory GlobalTheory.BaseSen

theorem GlobalTheory.BaseSen.rank_eq {O k M : Type} [CommRing O] [Nontrivial O] [Field k] [Algebra O k] [AddCommGroup M] [Module O M]
    [Module.Free O M] [Module.Finite O M] (lam : O) (hs : Function.Surjective (algebraMap O k))
    (hl : algebraMap O k lam = 0) {m : ℕ} (q : M →ₗ[O] (Fin m → k)) (hk : KerIs lam q) :
    Module.finrank O M ≤ m := by sorry
