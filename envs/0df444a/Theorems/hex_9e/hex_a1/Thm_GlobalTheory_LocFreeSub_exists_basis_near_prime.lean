-- Prove2me | Theorems.hex_9e.hex_a1.Thm_GlobalTheory_LocFreeSub_exists_basis_near_prime
-- name    : GlobalTheory.LocFreeSub.exists_basis_near_prime
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:35:05.401498+00:00
-- url     : https://prove2.me/theorems/9ea1a71e-cb6b-50a5-b388-5af78d91ef05
-- title:
--   Loc Free Sub: exists basis near prime
-- statement:
--   The Loc Free Sub construction uses the exists basis near prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectiveLatticeLocalBasis.lean#L11-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectiveLatticeLocalBasis.lean#L11-L111

import Mathlib
import Definitions.hex_91.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FaithfulSMulAlgClosure
import Definitions.hex_df.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemRingOver
import Definitions.hex_c0.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PiMapMemLocalSpan
import Definitions.hex_a5.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveLatticeLocalBasis
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing TensorProduct
open GlobalTheory GlobalTheory.QCoh GlobalTheory.Vert GlobalTheory.MixedLocalChains GlobalTheory.PerfdLat GlobalTheory.Published GlobalTheory.GroupBplus GlobalTheory.BplusDescent GlobalTheory.LatGlue
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (resG)
open GlobalTheory GlobalTheory.LocFreeSub

theorem GlobalTheory.LocFreeSub.exists_basis_near_prime : ∀ (R : Type) [CommRing R] [IsDomain R] (h : ℕ) (P : Submodule R (Fin h → R)), Module.Finite R P → Module.Projective R P → ∀ c : R, c ≠ 0 → (∀ x : Fin h → R, c • x ∈ P) → ∀ q : Ideal R, q.IsPrime → ∃ g ∉ q, ∃ b : Fin h → Fin h → R, (∀ l, b l ∈ P) ∧ (Matrix.of fun a l => b l a).det ≠ 0 ∧ ∀ u ∈ P, ∃ n : ℕ, g ^ n • u ∈ Submodule.span R (Set.range b) := by sorry
