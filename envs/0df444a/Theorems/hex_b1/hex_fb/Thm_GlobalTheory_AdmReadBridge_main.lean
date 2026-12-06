-- Prove2me | Theorems.hex_b1.hex_fb.Thm_GlobalTheory_AdmReadBridge_main
-- name    : GlobalTheory.AdmReadBridge.main
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T10:08:04.039332+00:00
-- url     : https://prove2.me/theorems/b1fbf317-dcbc-5c4b-be6f-164dfb798d48
-- title:
--   Adm Read Bridge: main
-- statement:
--   The Adm Read Bridge construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HodgeTateJumpsReadingRowAdm.lean#L15-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HodgeTateJumpsReadingRowAdm.lean#L15-L41

import Mathlib
import Definitions.hex_c6.hex_e2.Def_Formalism_SharpRestriction_LevelLetterCocycles_AdmissibleParameterJ
import Definitions.hex_1c.hex_49.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InducesWAndExistsEmb
import Definitions.hex_b1.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalTwistDual
import Definitions.hex_d1.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JumpIffMultNeZero
import Definitions.hex_0d.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineSummandAndDualFromInverseCharacterTwi
import Definitions.hex_68.hex_26.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmDecompIffDecompStatement
import Definitions.hex_40.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HodgeTateJumpsReadingRowAdm
import Theorems.hex_9f.hex_0b.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_main
import Theorems.hex_6c.hex_75.Thm_CrisExtension_Bridge_CrisLoc_CrisExtensionLemmas_main
import Theorems.hex_62.hex_d7.Thm_GlobalTheory_ArtinSchreierWitt_main
import Theorems.hex_fb.hex_da.Thm_GlobalTheory_DecompForms_main
import Theorems.hex_11.hex_1a.Thm_GlobalTheory_DiscEval_main
import Theorems.hex_ff.hex_f6.Thm_GlobalTheory_IsolatedTheoremThree_main
import Theorems.hex_03.hex_2c.Thm_GlobalTheory_MemLoc_SecUniq_main
import Theorems.hex_bf.hex_3d.Thm_GlobalTheory_NormPowSubOne_main
import Theorems.hex_f1.hex_b5.Thm_GlobalTheory_ProofStatement_main
import Theorems.hex_75.hex_f6.Thm_GlobalTheory_SimpStatement_main
import Theorems.hex_05.hex_e7.Thm_GlobalTheory_SummandJumps_main
import Theorems.hex_50.hex_8c.Thm_MulPowEq_Bridge_CrisLoc_MulPowEqLemmas_main
import Theorems.hex_67.hex_26.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory GlobalTheory.AdmReadBridge
set_option maxHeartbeats 1000000

theorem GlobalTheory.AdmReadBridge.main : ∀ D : D7, AdmissibleParameterJ.AdmRead D := by sorry
