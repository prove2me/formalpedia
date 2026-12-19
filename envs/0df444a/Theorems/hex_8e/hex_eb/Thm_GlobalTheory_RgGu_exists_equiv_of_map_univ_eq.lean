-- Prove2me | Theorems.hex_8e.hex_eb.Thm_GlobalTheory_RgGu_exists_equiv_of_map_univ_eq
-- name    : GlobalTheory.RgGu.exists_equiv_of_map_univ_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-19T00:28:30.678508+00:00
-- url     : https://prove2.me/theorems/8eeb74de-a65d-5272-a5ca-1e3ba1216d53
-- title:
--   Rg Gu: exists equiv of map univ eq
-- statement:
--   The Rg Gu construction uses the exists equiv of map univ eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/GenericUnitaryGL/GenericUnlinkedGL/ExistsEquivOfMapUnivEq.lean#L16-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/GenericUnitaryGL/GenericUnlinkedGL/ExistsEquivOfMapUnivEq.lean#L16-L24

import Mathlib
import Definitions.hex_3f.hex_21.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_GenericUnlinkedGL_UnlinkedRealize
import Definitions.hex_7f.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalSupportRealisedByProductStatement
import Definitions.hex_86.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerRankProductLeOneStatement
import Definitions.hex_c8.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerRankExtensionBoundStatement
import Definitions.hex_ac.hex_82.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandKazhdanLocalStatement
import Definitions.hex_c0.hex_84.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalSwapProductGenericStatement
import Definitions.hex_32.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NontrivialTwJacquetOfSurjective
import Definitions.hex_25.hex_cd.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_GenericUnlinkedGL_ExistsEquivOfMapUnivEq
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL
open GlobalTheory GlobalTheory.RgGu

theorem GlobalTheory.RgGu.exists_equiv_of_map_univ_eq {α : Type*} {h h' : ℕ} (x : Fin h → α) (y : Fin h' → α)
    (H : Finset.univ.val.map x = Finset.univ.val.map y) : ∃ e : Fin h ≃ Fin h', ∀ a, y (e a) = x a := by sorry
