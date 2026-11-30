-- Prove2me | Theorems.hex_8c.hex_0e.Thm_GlobalTheory_NL_GradedLat_zpow_ne_one
-- name    : GlobalTheory.NL.GradedLat.zpow_ne_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:41:48.956135+00:00
-- url     : https://prove2.me/theorems/8c0e8307-7f54-5e9f-8143-5c5bede48cf7
-- title:
--   Graded Lat: zpow ne one
-- statement:
--   The Graded Lat construction uses the zpow ne one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachExpansionLatticeGradedOfLevelLe.lean#L119-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachExpansionLatticeGradedOfLevelLe.lean#L119-L123

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_c0.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnramifiedSubfieldLeCyclotomicExt
import Definitions.hex_a6.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SingleMemOfSupportSubset
import Definitions.hex_2f.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachExpansionLatticeGradedOfLevelLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.GradedLat
variable {L : Type} [Field L] (v : AddValuation L (WithTop ℚ))

theorem GlobalTheory.NL.GradedLat.zpow_ne_one {l : ℕ} (hl : l.Prime) (hv : v (l : L) = 1) {s : ℕ} (hs : 1 ≤ s) (h2 : l = 2 → 2 ≤ s)
    {u : L} (hu : v (u - 1) = (s : WithTop ℚ)) (k : ℤ) (hk : k ≠ 0) : u ^ k ≠ 1 := by sorry
