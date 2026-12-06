-- Prove2me | Theorems.hex_68.hex_5b.Thm_GlobalTheory_HWL_exists_hw_fon_cmp_ties
-- name    : GlobalTheory.HWL.exists_hw_fon_cmp_ties
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T15:13:04.749267+00:00
-- url     : https://prove2.me/theorems/685bd3d3-8580-5a07-9864-07ac62e859b2
-- title:
--   HWL: exists hw fon cmp ties
-- statement:
--   The HWL construction uses the exists hw fon cmp ties property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsHwFonCmpTies.lean#L13-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsHwFonCmpTies.lean#L13-L19

import Mathlib
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_dc.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyThetaDeRhamFilZeroConcretePeriodStatement
import Definitions.hex_3a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticesExistAllLayersOfBhattScholzeStatement
import Definitions.hex_72.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsHwOfFonOfCmpOfStatement
import Definitions.hex_7c.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsHwFonCmpTies
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.HWL
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL

theorem GlobalTheory.HWL.exists_hw_fon_cmp_ties : GlobalTheory.Published.BhattScholzeCrystallineLattices →
    ∀ (L : LocTheory) (A : ∀ (l : ℕ) [Fact l.Prime], LocAinf l (L l)),
      (∀ (l : ℕ) [Fact l.Prime], LocTied l (L l) (A l)) →
      ∃ (H : HWOf L) (F : FonOf L A H), Nonempty (CmpOf L A H F) ∧ Nonempty (Formalism.MainNotions.LocalSituation.Ties L A H F) := by sorry
