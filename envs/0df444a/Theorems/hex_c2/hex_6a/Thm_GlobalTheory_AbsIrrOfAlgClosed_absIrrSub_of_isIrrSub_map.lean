-- Prove2me | Theorems.hex_c2.hex_6a.Thm_GlobalTheory_AbsIrrOfAlgClosed_absIrrSub_of_isIrrSub_map
-- name    : GlobalTheory.AbsIrrOfAlgClosed.absIrrSub_of_isIrrSub_map
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T21:10:06.165073+00:00
-- url     : https://prove2.me/theorems/c26aac87-6cdd-5c77-bc13-39ab4f621971
-- title:
--   Abs Irr Of Alg Closed: abs Irr Sub of is Irr Sub map
-- statement:
--   The Abs Irr Of Alg Closed construction uses the abs Irr Sub of is Irr Sub map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AbsIrrSubOfIsIrrSubMap.lean#L116-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AbsIrrSubOfIsIrrSubMap.lean#L116-L131

import Mathlib
import Definitions.hex_b8.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_SplitRep
import Definitions.hex_ef.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SpanRestrictEqTopOfAbsIrrSub
import Definitions.hex_5e.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IrreducibleSpanAfterMap
import Definitions.hex_5f.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AbsIrrSubOfIsIrrSubMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Polynomial
open GlobalTheory GlobalTheory.AbsIrrOfAlgClosed

theorem GlobalTheory.AbsIrrOfAlgClosed.absIrrSub_of_isIrrSub_map : ∀ {k Γ L : Type} [Field k] [Group Γ] [Field L] [IsAlgClosed L]
    (f : k →+* L) {a : ℕ} (ρ : Γ →* GL (Fin a) k) (W : Submodule k (Fin a → k)), IsInv ρ W →
    IsIrrSub (mapRep f ρ) (Submodule.span L ((fun v => f ∘ v) '' (W : Set (Fin a → k)))) →
    AbsIrrSub ρ W := by sorry
