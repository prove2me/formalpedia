-- Prove2me | Theorems.hex_50.hex_e2.Thm_GlobalTheory_Shin_NrmBasic_pow_finrank_eq_one
-- name    : GlobalTheory.Shin.NrmBasic.pow_finrank_eq_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:11:21.837154+00:00
-- url     : https://prove2.me/theorems/50e294b4-cda7-4769-86be-85d24721a149
-- title:
--   Nrm Basic: pow finrank eq one
-- statement:
--   The Nrm Basic construction uses the pow finrank eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaloisTwistedNormGLBasicProperties.lean#L57-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaloisTwistedNormGLBasicProperties.lean#L57-L60

import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_c5.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisTwistedNormGLBasicProperties
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.Shin GlobalTheory.Shin.NrmBasic
variable {F F' : Type} [Field F] [Field F'] [Algebra F F'] [Finite F']

theorem GlobalTheory.Shin.NrmBasic.pow_finrank_eq_one (s : F' ≃ₐ[F] F') : s ^ Module.finrank F F' = 1 := by sorry
