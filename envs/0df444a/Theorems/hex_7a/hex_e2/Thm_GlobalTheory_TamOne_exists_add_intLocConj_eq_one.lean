-- Prove2me | Theorems.hex_7a.hex_e2.Thm_GlobalTheory_TamOne_exists_add_intLocConj_eq_one
-- name    : GlobalTheory.TamOne.exists_add_intLocConj_eq_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:13:35.888621+00:00
-- url     : https://prove2.me/theorems/7ae273d4-0fb2-5572-82e3-2678417883fa
-- title:
--   Tam One: exists add int Loc Conj eq one
-- statement:
--   The Tam One construction uses the exists add int Loc Conj eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLocalTraceOneElement.lean#L35-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLocalTraceOneElement.lean#L35-L63

import Mathlib
import Definitions.hex_5b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntLocConjIntLocConj
import Definitions.hex_cb.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalTraceOneElement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open scoped TensorProduct
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdelicU GlobalTheory.TamOne
open GlobalTheory GlobalTheory.TamOne
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.TamOne.exists_add_intLocConj_eq_one (E : Type) [Field E] [NumberField E] [IsCMField E] (hU : Unr E)
    (v : HeightOneSpectrum (𝓞 (maximalRealSubfield E))) :
    ∃ w : intLoc (maximalRealSubfield E) E v, w + intLocConj v w = 1 := by sorry
