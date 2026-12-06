-- Prove2me | Theorems.hex_d0.hex_d9.Thm_GlobalTheory_NL_CokerFin_coker_killed
-- name    : GlobalTheory.NL.CokerFin.coker_killed
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T15:10:22.54701+00:00
-- url     : https://prove2.me/theorems/d0d9df25-1192-5fed-8ec4-6c91e070a97a
-- title:
--   Coker Fin: coker killed
-- statement:
--   The Coker Fin construction uses the coker killed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachNCokernelKilledByPower.lean#L19-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachNCokernelKilledByPower.lean#L19-L37

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_78.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemSatMOfSmul
import Definitions.hex_40.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachModuleUniquenessCharacterisationStatement
import Definitions.hex_fd.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqTopOfSpanImage
import Definitions.hex_e3.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FlatWachLetterRingCompletionOfDenseSaturatedStatement
import Definitions.hex_95.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachSaturationImageFreeAndSpansStatement
import Definitions.hex_bc.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachSaturationGammaStableAndSubOneMemPiSmulStatement
import Definitions.hex_4e.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachSaturationFrobeniusMemUpToQPowerStatement
import Definitions.hex_2f.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachSaturationQPowerMemFrobeniusSpanStatement
import Definitions.hex_15.hex_37.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachNCokernelKilledByPower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.CokerFin
set_option maxHeartbeats 1000000

theorem GlobalTheory.NL.CokerFin.coker_killed : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F) (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL), let W := (HW l).W K s LL h; let E := ((F l).E K s LL h).tie; let C := Cm l; ∀ (T₀ T₁ T₂ : Lt K LL) (ι : LatHom T₀.L T₁.L) (π : LatHom T₁.L T₂.L), IsCrys ((D.loc l).PD K) T₀.ρ → IsCrys ((D.loc l).PD K) T₁.ρ → IsCrys ((D.loc l).PD K) T₂.ρ → IsSESLat (Qp := ℚ_[l]) ι π → ∃ c : ℕ, ∀ z ∈ W.N T₂, (∃ y ∈ W.N T₁, W.map π y = ((l : ℕ) : AA K LL) ^ c • z) ∧ ∃ y ∈ W.N T₁, W.map π y = (letπ : AA K LL) ^ c • z := by sorry
