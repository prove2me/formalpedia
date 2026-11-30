-- Prove2me | Theorems.hex_5f.hex_d3.Thm_P2M_LateralTheory_E_AlgGlue__unit_case_c946f2d4b844
-- name    : P2M_LateralTheory_E_AlgGlue__unit_case_c946f2d4b844
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:03:52.100468+00:00
-- url     : https://prove2.me/theorems/5fd384dd-cc18-561f-9a01-36250966f560
-- title:
--   P2 M Lateral Theory E Alg Glue  unit case c946f2d4b844: P2 M Lateral Theory E Alg Glue  unit case c946f2d4b844
-- statement:
--   The P2 M Lateral Theory E Alg Glue  unit case c946f2d4b844 construction uses the P2 M Lateral Theory E Alg Glue  unit case c946f2d4b844 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/NonunitCase.lean#L20-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/NonunitCase.lean#L20-L26

import Definitions.hex_89.hex_4c.Def_Development_EtaleCohomology_EtaleSheaves_StandardChartsLineZero
import Definitions.hex_46.hex_76.Def_Development_EtaleCohomology_EtaleSheaves_NonunitCase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.StandardEtaleChartsIdempotentGluing
open LateralTheory LateralTheory.E LateralTheory.E.AlgGlue₂
variable {A K : Type} [CommRing A] [IsLocalRing A] [Field K] [Algebra A K]

theorem P2M_LateralTheory_E_AlgGlue__unit_case_c946f2d4b844 (S : Subalgebra A K) {u h e : K} (hu : u ∈ S) (hh : h ∈ S) (huh : u * h = 1)
    (he : e ∈ S) (hue : u - e ∈ mS S) (hee : e * e - e ∈ mS S) : e - 1 ∈ mS S := by sorry

alias «LateralTheory».«E».«AlgGlue₂».«unit_case» := P2M_LateralTheory_E_AlgGlue__unit_case_c946f2d4b844
