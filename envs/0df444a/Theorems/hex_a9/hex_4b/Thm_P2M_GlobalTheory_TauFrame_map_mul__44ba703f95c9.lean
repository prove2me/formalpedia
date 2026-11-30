-- Prove2me | Theorems.hex_a9.hex_4b.Thm_P2M_GlobalTheory_TauFrame_map_mul__44ba703f95c9
-- name    : P2M_GlobalTheory_TauFrame_map_mul__44ba703f95c9
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:14:27.661418+00:00
-- url     : https://prove2.me/theorems/a94b2302-c664-5667-b7c4-3cb359ba63e4
-- title:
--   P2 M Global Theory Tau Frame map mul  44ba703f95c9: P2 M Global Theory Tau Frame map mul  44ba703f95c9
-- statement:
--   The P2 M Global Theory Tau Frame map mul  44ba703f95c9 construction uses the P2 M Global Theory Tau Frame map mul  44ba703f95c9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsSubBasis.lean#L79-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsSubBasis.lean#L79-L83

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_ba.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSubBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
open Matrix
noncomputable section
open GlobalTheory GlobalTheory.TauFrame
variable {l : ℕ} [Fact l.Prime]

theorem P2M_GlobalTheory_TauFrame_map_mul__44ba703f95c9 {a b c : ℕ} (f : PadicComplex l ≃+* PadicComplex l)
    (A : Matrix (Fin a) (Fin b) (PadicComplex l)) (B : Matrix (Fin b) (Fin c) (PadicComplex l)) :
    (A * B).map f = A.map f * B.map f := by sorry

alias «GlobalTheory».«TauFrame».«map_mul'» := P2M_GlobalTheory_TauFrame_map_mul__44ba703f95c9
