-- Prove2me | Theorems.hex_af.hex_58.Thm_Formalism_L2_DIV_coeff_mul_fin
-- name    : Formalism.L2.DIV.coeff_mul_fin
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T14:41:46.940809+00:00
-- url     : https://prove2.me/theorems/af58472b-dfcf-492c-9ec1-f9bb0c7fd0b9
-- title:
--   DIV: coeff mul fin
-- statement:
--   The DIV construction uses the coeff mul fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/ProjLemmas.lean#L335-L352
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/ProjLemmas.lean#L335-L352

import Mathlib
import Definitions.hex_97.hex_96.Def_Formalism_LocalToGlobal_Divisibility_GoodPartHermitianSpec
import Definitions.hex_e7.hex_1f.Def_Formalism_LocalToGlobal_Divisibility_ClassSumLemmas
import Definitions.hex_dc.hex_f7.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ClassSumDualGeOfFamily
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.DivisionValues
variable {K : Type} [Field K] {G : Type} [Group G] [Fintype G]

theorem Formalism.L2.DIV.coeff_mul_fin (a b : MonoidAlgebra K G) (u : G) :
    (a * b).coeff u = ∑ s : G, a.coeff s * b.coeff (s⁻¹ * u) := by sorry
