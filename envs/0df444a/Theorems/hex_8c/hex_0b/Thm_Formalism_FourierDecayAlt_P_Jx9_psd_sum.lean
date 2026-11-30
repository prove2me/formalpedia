-- Prove2me | Theorems.hex_8c.hex_0b.Thm_Formalism_FourierDecayAlt_P_Jx9_psd_sum
-- name    : Formalism.FourierDecayAlt.P.Jx9.psd_sum
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T20:17:41.71002+00:00
-- url     : https://prove2.me/theorems/8c0bc65f-efbe-442b-a5a7-f30cb2010661
-- title:
--   Jx9: psd sum
-- statement:
--   The Jx9 construction uses the psd sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/AxiomsFromFamilies.lean#L30-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/AxiomsFromFamilies.lean#L30-L37

import Definitions.hex_c7.hex_19.Def_Formalism_HermitianCurvature_StatementJ
import Definitions.hex_99.hex_8b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AxiomsFromFamilies
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset NumberField Formalism.FourierDecayAlt Formalism.FourierDecayAlt.J
open scoped ComplexConjugate ComplexOrder
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Jx9
variable {α X : Type}

theorem Formalism.FourierDecayAlt.P.Jx9.psd_sum {ι : Type} {F : Finset α} (s : Finset ι) (k : ι → α → α → ℂ)
    (h : ∀ i ∈ s, A5.IsPSD F (k i)) : A5.IsPSD F (fun x y => ∑ i ∈ s, k i x y) := by sorry
