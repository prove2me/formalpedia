-- Prove2me | Theorems.hex_ca.hex_14.Thm_GlobalTheory_T_etaleSheafExtendScalars_zmod_section_locally_tmul
-- name    : GlobalTheory.T.etaleSheafExtendScalars_zmod_section_locally_tmul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T22:39:39.525777+00:00
-- url     : https://prove2.me/theorems/ca142c96-50b6-5899-951b-f3119b5630bf
-- title:
--   T: etale Sheaf Extend Scalars zmod section locally tmul
-- statement:
--   The T construction uses the etale Sheaf Extend Scalars zmod section locally tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleSheafExtendScalarsZmodSectionLocallyTmulStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleSheafExtendScalarsZmodSectionLocallyTmulStatement.lean#L7-L8

import Mathlib
import Definitions.hex_c6.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafExtendScalarsZmodSectionLocallyTmul
import Mathlib
import Definitions.hex_90.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtendScalarsUliftHomAdditive
import Definitions.hex_16.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafExtendScalarsZmodSectionLocallyTmulStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.etaleSheafExtendScalars_zmod_section_locally_tmul : ∀ (Q q : ℕ) [NeZero Q] (hq : q ∣ Q) (M : Shv (ZMod Q)) (U : Scheme.{0}) (y : Sec ((extSh (ZMod.castHom hq (ZMod q))).obj M) U), Loc U fun V g => ∃ x : Sec M V, extSh.sec (ZMod.castHom hq (ZMod q)) M V x = Sec.res g y := by sorry
