-- Prove2me | Theorems.hex_ab.hex_0a.Thm_P2M_GlobalTheory_Decompl_Near_mul___6191982cb9b7
-- name    : P2M_GlobalTheory_Decompl_Near_mul___6191982cb9b7
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T14:59:53.936804+00:00
-- url     : https://prove2.me/theorems/ab0a5b37-dab5-513f-bb95-97494d962402
-- title:
--   P2 M Global Theory Decompl Near mul   6191982cb9b7: P2 M Global Theory Decompl Near mul   6191982cb9b7
-- statement:
--   The P2 M Global Theory Decompl Near mul   6191982cb9b7 construction uses the P2 M Global Theory Decompl Near mul   6191982cb9b7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CoeffZeroEqZeroIff.lean#L51-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CoeffZeroEqZeroIff.lean#L51-L53

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_32.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsAlgClosedTiltFieldAndValuationRing
import Definitions.hex_eb.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffZeroEqZeroIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.Decompl
variable {A R : Type} [CommRing A] [CommRing R] (ι : A →+* R) (p : ℕ) (t : R)
variable {ι p t}

theorem P2M_GlobalTheory_Decompl_Near_mul___6191982cb9b7 {m : ℕ} {x : R} (hx : Near ι p t m x) (b : A) : Near ι p t m (ι b * x) := by sorry

alias «GlobalTheory».«Decompl».«Near».«mul_ι» := P2M_GlobalTheory_Decompl_Near_mul___6191982cb9b7
