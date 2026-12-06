-- Prove2me | Theorems.hex_81.hex_d5.Thm_P2M_GlobalTheory_HWL_IoLayer____X_eq_14488bd3747f
-- name    : P2M_GlobalTheory_HWL_IoLayer____X_eq_14488bd3747f
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:47:02.775467+00:00
-- url     : https://prove2.me/theorems/81d5184e-03a5-5092-a945-7595cc46c08d
-- title:
--   P2 M Global Theory HWL Io Layer    X eq 14488bd3747f: P2 M Global Theory HWL Io Layer    X eq 14488bd3747f
-- statement:
--   The P2 M Global Theory HWL Io Layer    X eq 14488bd3747f construction uses the P2 M Global Theory HWL Io Layer    X eq 14488bd3747f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TeichPow.lean#L29-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TeichPow.lean#L29-L41

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_b1.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsOfLayers
import Definitions.hex_c8.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqTeichmullerOfFrobenius
import Definitions.hex_6e.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedIntegersTensorEqLetterwiseProductAinf
import Definitions.hex_ac.hex_da.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TeichPow
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL PowerSeries
noncomputable section
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.IoLayer
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l}

theorem P2M_GlobalTheory_HWL_IoLayer____X_eq_14488bd3747f {K : FinExt l} {s : ℕ} {LL : FinExt l} {Γ : GamS P K s LL} (R : WSer Γ)
    (g : ↥(GK K)) (c : ℤ_[l]) (hc : (c : ℚ_[l]) = (P.χQ g : ℚ_[l])) :
    R.γ₀ (Γ.resΓ g) X = PowerSeries.map (algebraMap ℤ_[l] ↥(OL LL)) (binomialSeries ℤ_[l] c) - 1 := by sorry

alias «GlobalTheory».«HWL».«IoLayer».«γ₀_X_eq» := P2M_GlobalTheory_HWL_IoLayer____X_eq_14488bd3747f
