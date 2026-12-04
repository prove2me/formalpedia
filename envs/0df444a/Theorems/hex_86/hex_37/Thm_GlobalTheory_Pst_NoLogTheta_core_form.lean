-- Prove2me | Theorems.hex_86.hex_37.Thm_GlobalTheory_Pst_NoLogTheta_core_form
-- name    : GlobalTheory.Pst.NoLogTheta.core_form
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T05:33:19.099022+00:00
-- url     : https://prove2.me/theorems/86371386-a481-57fe-9b5d-4848b7927ce4
-- title:
--   No Log Theta: core form
-- statement:
--   The No Log Theta construction uses the core form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EigenAdd.lean#L48-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EigenAdd.lean#L48-L112

import Mathlib
import Definitions.hex_f7.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteDimensionalWdSpace
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_38.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFinExt
import Definitions.hex_ec.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AcrisGaloisActionFontaineTEqCyclotomic
import Definitions.hex_ac.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BdRGaloisInvariantsEqFinExt
import Definitions.hex_cb.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoeffEqMkRootT
import Definitions.hex_cc.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EigenAdd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst GlobalTheory.MemLoc
open scoped Formalism.Per
open GlobalTheory GlobalTheory.Pst GlobalTheory.Pst.NoLogTheta
set_option allowUnsafeReducibility true in
attribute [local irreducible] Per.Acris Per.Bcris

theorem GlobalTheory.Pst.NoLogTheta.core_form (l : ℕ) [Fact l.Prime] (C : Core l) (b : Per.BdR l) (d : GQ l → Per.BdRp l)
    (hb : ∀ g : GQ l, Per.σD g b = b + algebraMap (Per.BdRp l) (Per.BdR l) (d g * C.j C.t)) :
    ∃ (a : ℚ_[l]) (v : Per.BdRp l), b = algebraMap (Per.BdRp l) (Per.BdR l)
      (C.o (algebraMap ℚ_[l] (Om l) a) + C.j C.t * v) := by sorry
