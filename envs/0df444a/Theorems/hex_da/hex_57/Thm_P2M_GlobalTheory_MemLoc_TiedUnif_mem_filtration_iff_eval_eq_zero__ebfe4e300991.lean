-- Prove2me | Theorems.hex_da.hex_57.Thm_P2M_GlobalTheory_MemLoc_TiedUnif_mem_filtration_iff_eval_eq_zero__ebfe4e300991
-- name    : P2M_GlobalTheory_MemLoc_TiedUnif_mem_filtration_iff_eval_eq_zero__ebfe4e300991
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T10:42:21.931822+00:00
-- url     : https://prove2.me/theorems/da5793fe-49c6-5880-a98e-856cefb58155
-- title:
--   P2 M Global Theory Mem Loc Tied Unif mem filtration iff eval eq zero  ebfe4e300991: P2 M Global Theory Mem Loc Tied Unif mem filtration iff eval eq zero  ebfe4e300991
-- statement:
--   The P2 M Global Theory Mem Loc Tied Unif mem filtration iff eval eq zero  ebfe4e300991 construction uses the P2 M Global Theory Mem Loc Tied Unif mem filtration iff eval eq zero  ebfe4e300991 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemFilPIffEvPt.lean#L56-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemFilPIffEvPt.lean#L56-L60

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_c7.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemDeRhamFiltrationIffXiPow
import Definitions.hex_f5.hex_10.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BdRPlusFiltrationEqFontaineXiPow
import Definitions.hex_f1.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BdRPlusIsDomainBdRIsField
import Definitions.hex_38.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFinExt
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_fb.hex_d5.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisIncl
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_15.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemFilPIffEvPt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct
open scoped Formalism.Per
open GlobalTheory GlobalTheory.MemLoc GlobalTheory.MemLoc.TiedUnif
variable {l : ℕ} [Fact l.Prime]

theorem P2M_GlobalTheory_MemLoc_TiedUnif_mem_filtration_iff_eval_eq_zero__ebfe4e300991 {e : Per.Fl l} (he : IsEps e) (n : ℕ) (y : Per.BdRp l) :
    y ∈ Per.FilP l n ↔ Per.ev l n y = 0 := by sorry

alias «GlobalTheory».«MemLoc».«TiedUnif».«mem_filtration_iff_eval_eq_zero'» := P2M_GlobalTheory_MemLoc_TiedUnif_mem_filtration_iff_eval_eq_zero__ebfe4e300991
