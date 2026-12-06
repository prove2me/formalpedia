-- Prove2me | Theorems.hex_70.hex_b1.Thm_P2M_GlobalTheory_NL_SatPhiSpan_satM_Qpow_mem__span_cb7821e6ead7
-- name    : P2M_GlobalTheory_NL_SatPhiSpan_satM_Qpow_mem__span_cb7821e6ead7
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:43:09.77936+00:00
-- url     : https://prove2.me/theorems/70b191ae-9fee-5807-b85c-cc9025eac0d4
-- title:
--   P2 M Global Theory NL Sat Phi Span sat M Qpow mem  span cb7821e6ead7: P2 M Global Theory NL Sat Phi Span sat M Qpow mem  span cb7821e6ead7
-- statement:
--   The P2 M Global Theory NL Sat Phi Span sat M Qpow mem  span cb7821e6ead7 construction uses the P2 M Global Theory NL Sat Phi Span sat M Qpow mem  span cb7821e6ead7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachSaturationQPowerMemFrobeniusSpan.lean#L286-L292
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachSaturationQPowerMemFrobeniusSpan.lean#L286-L292

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_78.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemSatMOfSmul
import Definitions.hex_aa.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachSaturationQPowerMemFrobeniusSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.SatPhiSpan
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices GlobalTheory.NL.Coker

theorem P2M_GlobalTheory_NL_SatPhiSpan_satM_Qpow_mem__span_cb7821e6ead7 : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL), let W := (HW l).W K s LL h; ∀ (T₁ T₂ : Lt K LL) (π : LatHom T₁.L T₂.L), IsCrys ((D.loc l).PD K) T₁.ρ → IsCrys ((D.loc l).PD K) T₂.ρ → FreeA W T₂ (GlobalTheory.NL.Coker.satM l ((W.N T₁).map (mapA W π)) (W.N T₂)) → IsBaseChange W.EE (GlobalTheory.NL.Coker.satM l ((W.N T₁).map (mapA W π)) (W.N T₂)).subtype → ∀ y ∈ GlobalTheory.NL.Coker.satM l ((W.N T₁).map (mapA W π)) (W.N T₂), ∃ k : ℕ, W.Q ^ k • y ∈ φspan W T₂ (GlobalTheory.NL.Coker.satM l ((W.N T₁).map (mapA W π)) (W.N T₂)) := by sorry

alias «GlobalTheory».«NL».«SatPhiSpan».«satM_Qpow_mem_φspan» := P2M_GlobalTheory_NL_SatPhiSpan_satM_Qpow_mem__span_cb7821e6ead7
