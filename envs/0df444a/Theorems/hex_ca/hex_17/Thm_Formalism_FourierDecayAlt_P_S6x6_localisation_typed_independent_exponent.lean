-- Prove2me | Theorems.hex_ca.hex_17.Thm_Formalism_FourierDecayAlt_P_S6x6_localisation_typed_independent_exponent
-- name    : Formalism.FourierDecayAlt.P.S6x6.localisation_typed_independent_exponent
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T21:25:31.460064+00:00
-- url     : https://prove2.me/theorems/ca17a207-5125-456a-b7de-4537502946d6
-- title:
--   S6x6: localisation typed independent exponent
-- statement:
--   The S6x6 construction uses the localisation typed independent exponent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LocalisationTypedIndependentExponent.lean#L49-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LocalisationTypedIndependentExponent.lean#L49-L81

import Definitions.hex_c7.hex_e4.Def_Formalism_HermitianCurvature_PrimeToDifferent
import Definitions.hex_76.hex_10.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LocalisationTypedIndependentExponent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.S6x6
open NumberField NumberField.IsCMField Module Formalism.FourierDecayAlt.S6
open scoped nonZeroDivisors
variable (E : Type) [Field E] [NumberField E] [IsCMField E]

theorem Formalism.FourierDecayAlt.P.S6x6.localisation_typed_independent_exponent (g : ℕ) (k ν ν' : ℤ) (hc : PrimeToDifferent E g)
    (P : Ideal (𝓞 (maximalRealSubfield E))) (hP : P.IsPrime)
    (hgP : (g : 𝓞 (maximalRealSubfield E)) ∈ P) (t : E)
    (ht : t ∈ locAt E P (zsub E (idl E g k ν))) : t ∈ locAt E P (zsub E (idl E g k ν')) := by sorry
