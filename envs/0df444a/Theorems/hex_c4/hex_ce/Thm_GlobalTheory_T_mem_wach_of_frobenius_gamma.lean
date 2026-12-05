-- Prove2me | Theorems.hex_c4.hex_ce.Thm_GlobalTheory_T_mem_wach_of_frobenius_gamma
-- name    : GlobalTheory.T.mem_wach_of_frobenius_gamma
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T16:08:17.883112+00:00
-- url     : https://prove2.me/theorems/c4cebba5-b232-57b3-a125-a28d34f43073
-- title:
--   T: mem wach of frobenius gamma
-- statement:
--   The T construction uses the mem wach of frobenius gamma property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemWachOfFrobeniusGammaStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemWachOfFrobeniusGammaStatement.lean#L7-L8

import Mathlib
import Definitions.hex_d4.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemWachOfFrobeniusGamma
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_c6.hex_34.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemWachOfFrobeniusGammaStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.mem_wach_of_frobenius_gamma : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL), let W := (HW l).W K s LL h; let E := ((F l).E K s LL h).tie; ∀ T : Lt K LL, IsCrys ((D.loc l).PD K) T.ρ → ∀ (M : ℕ) (m : W.DD T), W.φD T m - m ∈ invN W T (W.Q ^ M) → W.γ T m - m ∈ aN W T letπ → m ∈ W.N T := by sorry
