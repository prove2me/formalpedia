-- Prove2me | Theorems.hex_5c.hex_3a.Thm_GlobalTheory_T_linked_bundles_good_of_local_langlands
-- name    : GlobalTheory.T.linked_bundles_good_of_local_langlands
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T10:07:37.958703+00:00
-- url     : https://prove2.me/theorems/5c3a5aed-5398-5378-bf89-0a596ff6d498
-- title:
--   T: linked bundles good of local langlands
-- statement:
--   The T construction uses the linked bundles good of local langlands property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LinkedBundlesGoodOfLocalLanglandsStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LinkedBundlesGoodOfLocalLanglandsStatement.lean#L11-L12

import Mathlib
import Definitions.hex_e3.hex_42.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LinkedBundlesGoodOfLocalLanglands
import Definitions.hex_53.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_OExt
import Definitions.hex_73.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsComp
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_9a.hex_61.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DepthZeroInertia_36e5d1c092e6294f
import Definitions.hex_f2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSupportOfIsSubquotientProdIrr
import Definitions.hex_50.hex_13.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_GoodReductionCondition
import Definitions.hex_fc.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LinkedBundlesGoodOfLocalLanglandsStatement
import Theorems.hex_93.hex_a5.Thm_Formalism_MainNotions_ColumnSystems_Pf_SegHyp_p0

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.RT GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Fc
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.linked_bundles_good_of_local_langlands : GlobalTheory.GLq.Green → GlobalTheory.Published.ZelevinskyPolynomialRing → GlobalTheory.Published.DepthZeroInertia → ∀ (hL : GlobalTheory.Published.LocalLanglandsGL) (N : NExt hL) (S : SExt) (Γ : GeoP), (∀ K B f T w Z Wt p0 t nch n xd c, N K B f T w Z Wt p0 t nch n xd c → Nonempty (GlobalTheory.HeightCounting.Up.NEb hL K B f T w Z Wt p0 t nch n xd c)) → RL.At (prmR N S Γ) (fun Q L => Row Q L (AtAll fun D _ _ (_ : Bundle _ _ _) => Formalism.BasicNotions.GoodFTAll D)) ∧ RL.At (prmR N S Γ) RL.GoodReductionCondition := by sorry
