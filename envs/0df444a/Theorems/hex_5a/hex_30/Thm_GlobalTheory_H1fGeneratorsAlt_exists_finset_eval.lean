-- Prove2me | Theorems.hex_5a.hex_30.Thm_GlobalTheory_H1fGeneratorsAlt_exists_finset_eval
-- name    : GlobalTheory.H1fGeneratorsAlt.exists_finset_eval
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T02:02:54.602301+00:00
-- url     : https://prove2.me/theorems/5a30a20b-1dfb-58e7-9b0e-be6409c71c95
-- title:
--   H1f Generators Alt: exists finset eval
-- statement:
--   The H1f Generators Alt construction uses the exists finset eval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/H1fTSpanCardBound.lean#L18-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/H1fTSpanCardBound.lean#L18-L41

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_bc.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoboundaryMemBlochKatoCocycles
import Definitions.hex_bb.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankH1fDeRham
import Definitions.hex_25.hex_66.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_H1fTSpanCardBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
noncomputable section
open GlobalTheory GlobalTheory.H1fGeneratorsAlt
variable {G V LL : Type} [Field LL] [AddCommGroup V] [Module LL V]

theorem GlobalTheory.H1fGeneratorsAlt.exists_finset_eval (W : Submodule LL (G → V)) [Module.Finite LL ↥W] :
    ∃ s : Finset G, ∀ c ∈ W, (∀ g ∈ s, c g = 0) → c = 0 := by sorry
