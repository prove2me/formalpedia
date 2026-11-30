-- Prove2me | Theorems.hex_75.hex_26.Thm_P2M_LateralTheory_E_AlgGlue__AlgGlue_of_6161b6883ccd
-- name    : P2M_LateralTheory_E_AlgGlue__AlgGlue_of_6161b6883ccd
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:03:16.48059+00:00
-- url     : https://prove2.me/theorems/75265d77-2694-50ae-9065-e743b69720ae
-- title:
--   P2 M Lateral Theory E Alg Glue  Alg Glue of 6161b6883ccd: P2 M Lateral Theory E Alg Glue  Alg Glue of 6161b6883ccd
-- statement:
--   The P2 M Lateral Theory E Alg Glue  Alg Glue of 6161b6883ccd construction uses the P2 M Lateral Theory E Alg Glue  Alg Glue of 6161b6883ccd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/NonunitCase.lean#L41-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/NonunitCase.lean#L41-L66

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

theorem P2M_LateralTheory_E_AlgGlue__AlgGlue_of_6161b6883ccd (hL : IdemLift) (hF : LateralTheory.E.LZProperCut.LZHensFinite) : AlgGlue := by sorry

alias «LateralTheory».«E».«AlgGlue₂».«AlgGlue_of» := P2M_LateralTheory_E_AlgGlue__AlgGlue_of_6161b6883ccd
