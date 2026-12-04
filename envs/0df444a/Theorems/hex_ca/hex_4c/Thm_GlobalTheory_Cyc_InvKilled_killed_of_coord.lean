-- Prove2me | Theorems.hex_ca.hex_4c.Thm_GlobalTheory_Cyc_InvKilled_killed_of_coord
-- name    : GlobalTheory.Cyc.InvKilled.killed_of_coord
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:34:33.137673+00:00
-- url     : https://prove2.me/theorems/ca4cbbaa-2808-56b7-9c13-c38f30f12d09
-- title:
--   Inv Killed: killed of coord
-- statement:
--   The Inv Killed construction uses the killed of coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/InvariantsVanishAtPrimeOfAdmissible.lean#L106-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/InvariantsVanishAtPrimeOfAdmissible.lean#L106-L119

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_42.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTauComponentFrameOfLatticeStatement
import Definitions.hex_d1.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrimePowSmulMemOfTwistedInvariantModLatticeStatement
import Definitions.hex_7b.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsContinuousGaloisLatticeMatrixIntegralStatement
import Definitions.hex_53.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowSmulMemOL
import Definitions.hex_cc.hex_80.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvariantsVanishAtPrimeOfAdmissible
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
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
open GlobalTheory GlobalTheory.Cyc GlobalTheory.Cyc.InvKilled
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.Cyc.InvKilled.killed_of_coord (K LL : FinExt l) (T : LocLat ↥(GK K) ℚ_[l] ↥LL.1 ↥(OL LL)) {d : ℕ}
    (M : GQ l → Matrix (Fin d) (Fin d) (PadicComplex l))
    (A : ↥(OL LL) → Matrix (Fin d) (Fin d) (PadicComplex l)) (hM : IsMat K LL T M A) (c : ℕ)
    (H : ∀ y : Fin d → ℚ_[l], (∀ σ ∈ GK K,
      (M σ).mulVec (fun a => algebraMap ℚ_[l] (PadicComplex l) (y a)) -
        (fun a => algebraMap ℚ_[l] (PadicComplex l) (y a)) ∈ ball l d) →
      ∀ a, ‖(l : ℚ_[l]) ^ c * y a‖ ≤ 1)
    (v : T.V) (hw : ∀ g : ↥(GK K), T.ρ g v - v ∈ T.L.T) : (l : ↥LL.1) ^ c • v ∈ T.L.T := by sorry
