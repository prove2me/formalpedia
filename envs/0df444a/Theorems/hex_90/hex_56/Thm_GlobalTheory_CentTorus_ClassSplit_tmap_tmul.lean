-- Prove2me | Theorems.hex_90.hex_56.Thm_GlobalTheory_CentTorus_ClassSplit_tmap_tmul
-- name    : GlobalTheory.CentTorus.ClassSplit.tmap_tmul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T16:48:10.342295+00:00
-- url     : https://prove2.me/theorems/90565607-6403-5328-baf9-548e7b6cd45e
-- title:
--   Class Split: tmap tmul
-- statement:
--   The Class Split construction uses the tmap tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteOfSurjective.lean#L23-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteOfSurjective.lean#L23-L24

import Mathlib
import Definitions.hex_65.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSimR
import Definitions.hex_b8.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDoubleCosetOfInvolutive
import Definitions.hex_e4.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsContinuousFiniteAdeleEquivRatIntStatement
import Definitions.hex_09.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousRestrStatement
import Definitions.hex_af.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RatFiniteAdelesSplitAwayFromPrimePadicStatement
import Definitions.hex_f9.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteOfSurjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.LKTrip GlobalTheory.CentTorus
open scoped TensorProduct
open GlobalTheory GlobalTheory.CentTorus GlobalTheory.CentTorus.ClassSplit
variable {A B L : Type} [CommRing A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B] [CommRing L] [Algebra ℚ L]

theorem GlobalTheory.CentTorus.ClassSplit.tmap_tmul (π : A →ₐ[ℚ] B) (l : L) (a : A) : tmap π (l ⊗ₜ[ℚ] a) = π a ⊗ₜ[ℚ] l := by sorry
