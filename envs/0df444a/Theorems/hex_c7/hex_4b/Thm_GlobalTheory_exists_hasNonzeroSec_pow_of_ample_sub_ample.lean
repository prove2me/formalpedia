-- Prove2me | Theorems.hex_c7.hex_4b.Thm_GlobalTheory_exists_hasNonzeroSec_pow_of_ample_sub_ample
-- name    : GlobalTheory.exists_hasNonzeroSec_pow_of_ample_sub_ample
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T18:46:13.678636+00:00
-- url     : https://prove2.me/theorems/c74bd4db-bb06-530e-a98c-2afa5238074c
-- title:
--   Global Theory: exists has Nonzero Sec pow of ample sub ample
-- statement:
--   The Global Theory construction uses the exists has Nonzero Sec pow of ample sub ample property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHasNonzeroSecPowOfAmpleSubAmple.lean#L10-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHasNonzeroSecPowOfAmpleSubAmple.lean#L10-L67

import Mathlib
import Definitions.hex_43.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraicMorseExistsSectionAmpleSubGeneratedStatement
import Definitions.hex_6e.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHasNonzeroSecPowOfAmpleSubAmple
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e7.hex_d0.Thm_P2M_UpperTheory_Reformulated_B_Qe3b_measurePreserving_swapPi__572dad87e320

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Filter Asymptotics
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Twist
open GlobalTheory

theorem GlobalTheory.exists_hasNonzeroSec_pow_of_ample_sub_ample : ∀ (k : Type) [Field k] [Infinite k] (X : Scheme.{0}) [IsIntegral X] [Algebra k Γ(X, ⊤)], IsProjOver (strHom k X) → ∀ d : ℕ, topologicalKrullDim X ≤ (d + 1 : ℕ) → ∀ (L B M : LB X) (hL : IsAmpleLB L) (hB : IsAmpleLB B) (hM : M.IsLB), cls L hL.isLB = cls M hM + cls B hB.isLB → ((d : ℤ) + 1) * interNum k (GlobalTheory.structureModule X) (Fin.cons B (fun _ : Fin d => L) : Fin (d + 1) → LB X) < topSelfIntersection k L (d + 1) → ∃ r, 1 ≤ r ∧ HasNonzeroSec (lbPow M r) := by sorry
