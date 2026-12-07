-- Prove2me | Theorems.hex_c2.hex_b0.Thm_GlobalTheory_NL_WachModulePoleQuotient_wachModule_consequences_poleQuotient
-- name    : GlobalTheory.NL.WachModulePoleQuotient.wachModule_consequences_poleQuotient
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T18:00:23.006821+00:00
-- url     : https://prove2.me/theorems/c2b0d504-f757-5867-842f-f02b869b22cc
-- title:
--   Wach Module Pole Quotient: wach Module consequences pole Quotient
-- statement:
--   The Wach Module Pole Quotient construction uses the wach Module consequences pole Quotient property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachModuleConsequencesPoleQuotient.lean#L15-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachModuleConsequencesPoleQuotient.lean#L15-L43

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_2d.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachModuleInverseQuotientFreeFiniteCrystallineStatement
import Definitions.hex_c7.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineLatticeHodgeTateJumpsFiniteStatement
import Definitions.hex_19.hex_27.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ProdGammaSubJumpUnitsAnnihilatesQuotientStatement
import Definitions.hex_5f.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GammaEigenvalueOnWachLatticeQPowerQuotientStatement
import Definitions.hex_54.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachModuleConsequencesPoleQuotient
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.WachModulePoleQuotient
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

theorem GlobalTheory.NL.WachModulePoleQuotient.wachModule_consequences_poleQuotient : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F), gammaSemisimpleQuotientGlobal D HW F := by sorry
