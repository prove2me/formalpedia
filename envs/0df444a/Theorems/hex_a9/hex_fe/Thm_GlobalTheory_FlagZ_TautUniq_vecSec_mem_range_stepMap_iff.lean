-- Prove2me | Theorems.hex_a9.hex_fe.Thm_GlobalTheory_FlagZ_TautUniq_vecSec_mem_range_stepMap_iff
-- name    : GlobalTheory.FlagZ.TautUniq.vecSec_mem_range_stepMap_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T10:58:35.695488+00:00
-- url     : https://prove2.me/theorems/a9feeaf5-81a5-5437-bbd2-6d07730e8a5c
-- title:
--   Taut Uniq: vec Sec mem range step Map iff
-- statement:
--   The Taut Uniq construction uses the vec Sec mem range step Map iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StepMapSectionRange.lean#L59-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StepMapSectionRange.lean#L59-L82

import Mathlib
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSqColGrLineOfOrthogonal
import Definitions.hex_b3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RestrictPullbackIsoHomAppPullbackSections
import Definitions.hex_7a.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColSec
import Definitions.hex_35.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VecSecCol
import Definitions.hex_1c.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StepMapSectionRange
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.VB GlobalTheory.FlagZ
  GlobalTheory.FlagZ.TautUniq
open GlobalTheory GlobalTheory.FlagZ GlobalTheory.FlagZ.TautUniq

theorem GlobalTheory.FlagZ.TautUniq.vecSec_mem_range_stepMap_iff : ∀ (ι : Type) [Fintype ι] (N : ℕ)
    (fl : ∀ _ : ι, Vert.Flag ((Scheme.Modules.pullback (flStr ι N)).obj (Taut.stdE N)) N), Taut.IsTaut ι N fl →
    ∀ (A : Type) [CommRing A] (h : ι → GL (Fin N) A) (y : Sp A ⟶ Sp ℤ)
      (hy : flagPt (Prod.fst : ι × Fin (N + 1) → ι) Prod.snd h ≫ flStr ι N = y) (a : ι) (l : Fin (N + 1))
      (v : Fin N → A),
    vecSec y v ∈ Set.range ((stepMap ι N fl (flagPt (Prod.fst : ι × Fin (N + 1) → ι) Prod.snd h) y hy a l).app ⊤) ↔
      v ∈ Submodule.span A (Set.range fun j : Fin l => fun i => (h a).1 i (Fin.castLE l.is_le j)) := by sorry
