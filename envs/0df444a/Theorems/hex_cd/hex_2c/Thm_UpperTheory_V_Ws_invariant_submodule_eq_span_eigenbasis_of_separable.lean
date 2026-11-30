-- Prove2me | Theorems.hex_cd.hex_2c.Thm_UpperTheory_V_Ws_invariant_submodule_eq_span_eigenbasis_of_separable
-- name    : UpperTheory.V.Ws.invariant_submodule_eq_span_eigenbasis_of_separable
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T13:12:32.309137+00:00
-- url     : https://prove2.me/theorems/cd2cac93-bd9d-580f-919b-ce47a44cad46
-- title:
--   Ws: invariant submodule eq span eigenbasis of separable
-- statement:
--   The Ws construction uses the invariant submodule eq span eigenbasis of separable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/StabilizerIndexBounds/InvariantSubmoduleEqSpanEigenbasisOfSeparable.lean#L35-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/StabilizerIndexBounds/InvariantSubmoduleEqSpanEigenbasisOfSeparable.lean#L35-L71

import Definitions.hex_09.hex_f8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_UniversalOrdinaryDeterminantRing
import Definitions.hex_6e.hex_bb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_IsUnitOrIsUnitOfAddOne
import Definitions.hex_cf.hex_6d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_MonomialRepresentations_CoordSub
import Definitions.hex_7e.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_StabilizerIndexBounds_InvariantSubmoduleEqSpanEigenbasisOfSeparable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial Matrix UpperTheory.V

theorem UpperTheory.V.Ws.invariant_submodule_eq_span_eigenbasis_of_separable :
    ∀ (K : Type) [Field K] [IsAlgClosed K] (n : ℕ) (M : Matrix (Fin n) (Fin n) K), M.charpoly.Separable →
      ∃ b : Module.Basis (Fin n) K (Fin n → K), ∀ W : Submodule K (Fin n → K), (∀ v ∈ W, M *ᵥ v ∈ W) →
        W = Submodule.span K (b '' {i | b i ∈ W}) := by sorry
