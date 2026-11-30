-- Prove2me | Theorems.hex_d7.hex_1f.Thm_GlobalTheory_AbsIrrOfAlgClosed_span_restrict_eq_top_of_isIrrSub_map
-- name    : GlobalTheory.AbsIrrOfAlgClosed.span_restrict_eq_top_of_isIrrSub_map
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:09:51.709866+00:00
-- url     : https://prove2.me/theorems/d71fd9b0-2f4c-5619-acd3-3d11e9cee372
-- title:
--   Abs Irr Of Alg Closed: span restrict eq top of is Irr Sub map
-- statement:
--   The Abs Irr Of Alg Closed construction uses the span restrict eq top of is Irr Sub map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AbsIrrSubOfIsIrrSubMap.lean#L9-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AbsIrrSubOfIsIrrSubMap.lean#L9-L114

import Mathlib
import Definitions.hex_b8.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_SplitRep
import Definitions.hex_ef.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SpanRestrictEqTopOfAbsIrrSub
import Definitions.hex_5e.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IrreducibleSpanAfterMap
import Definitions.hex_5f.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AbsIrrSubOfIsIrrSubMap
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict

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

theorem GlobalTheory.AbsIrrOfAlgClosed.span_restrict_eq_top_of_isIrrSub_map {k Γ L : Type} [Field k] [Group Γ] [Field L]
    [IsAlgClosed L] (f : k →+* L) {a : ℕ} (ρ : Γ →* GL (Fin a) k)
    (W : Submodule k (Fin a → k)) (hW : Stable (matRep ((Units.coeHom _).comp ρ)) W)
    (habs : IsIrrSub (mapRep f ρ) (Submodule.span L ((fun v => f ∘ v) '' (W : Set (Fin a → k))))) :
    Submodule.span k (Set.range fun g =>
      (matRep ((Units.coeHom _).comp ρ) g).restrict (hW g)) = ⊤ := by sorry
