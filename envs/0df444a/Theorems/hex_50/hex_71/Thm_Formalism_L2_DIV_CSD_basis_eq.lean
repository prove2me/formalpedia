-- Prove2me | Theorems.hex_50.hex_71.Thm_Formalism_L2_DIV_CSD_basis_eq
-- name    : Formalism.L2.DIV.CSD.basis_eq
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T07:49:18.051862+00:00
-- url     : https://prove2.me/theorems/5071b5fa-af2c-4bfb-8fa2-cc7d02ffc30c
-- title:
--   CSD: basis eq
-- statement:
--   The CSD construction uses the basis eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/ClassSumLemmas.lean#L67-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/ClassSumLemmas.lean#L67-L69

import Definitions.hex_06.hex_af.Def_Formalism_LocalToGlobal_Divisibility_ClassSum
import Definitions.hex_e7.hex_1f.Def_Formalism_LocalToGlobal_Divisibility_ClassSumLemmas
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
open Formalism Formalism.L2 Formalism.L2.DIV Formalism.L2.DIV.CSD
open Formalism.DivisionValues
variable {K : Type} [Field K] [NumberField K] [StarRing K] (S : CSD K)

theorem Formalism.L2.DIV.CSD.basis_eq (h : S.HasRatBasis) : S.basis = h.choose := by sorry
