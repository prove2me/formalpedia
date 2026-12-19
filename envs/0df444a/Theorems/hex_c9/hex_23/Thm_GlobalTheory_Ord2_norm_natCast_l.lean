-- Prove2me | Theorems.hex_c9.hex_23.Thm_GlobalTheory_Ord2_norm_natCast_l
-- name    : GlobalTheory.Ord2.norm_natCast_l
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T10:14:54.851434+00:00
-- url     : https://prove2.me/theorems/c923f98c-d54c-533a-b32f-d9039da9f454
-- title:
--   Ord2: norm nat Cast l
-- statement:
--   The Ord2 construction uses the norm nat Cast l property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EqZeroOfForallNormLe.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EqZeroOfForallNormLe.lean#L17-L19

import Mathlib
import Definitions.hex_98.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PowMulMemAdd
import Definitions.hex_ec.hex_a1.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_NormLeOneOfMemCoef
import Definitions.hex_14.hex_79.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EqZeroOfForallNormLe
import Theorems.hex_6f.hex_ec.Thm_GlobalTheory_UnramValue_norm_natCast_l

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.Ord2
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.Ord2.norm_natCast_l : ‖((l : ℕ) : Qbar l)‖ = (l : ℝ)⁻¹ := by sorry
