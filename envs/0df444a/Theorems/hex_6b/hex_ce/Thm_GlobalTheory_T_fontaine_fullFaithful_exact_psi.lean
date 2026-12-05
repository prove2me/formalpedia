-- Prove2me | Theorems.hex_6b.hex_ce.Thm_GlobalTheory_T_fontaine_fullFaithful_exact_psi
-- name    : GlobalTheory.T.fontaine_fullFaithful_exact_psi
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T15:17:46.285737+00:00
-- url     : https://prove2.me/theorems/6bceb6c8-cc3d-5eae-af7a-79dd5102ec25
-- title:
--   T: fontaine full Faithful exact psi
-- statement:
--   The T construction uses the fontaine full Faithful exact psi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FontaineFullFaithfulExactPsiStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FontaineFullFaithfulExactPsiStatement.lean#L8-L9

import Mathlib
import Definitions.hex_a6.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FontaineFullFaithfulExactPsi
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_14.hex_27.Def_Formalism_SharpRestriction_LevelLetterCocycles_InvariantsGenerators
import Definitions.hex_0d.hex_35.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FontaineFullFaithfulExactPsiStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions Formalism.MainNotions.N
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.fontaine_fullFaithful_exact_psi : ∀ (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW), Formalism.MainNotions.InvariantsGenerators.LitFont D HW F := by sorry
