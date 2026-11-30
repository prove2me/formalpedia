-- Prove2me | Theorems.hex_4f.hex_cc.Thm_GlobalTheory_T_affine_space_smooth_normal
-- name    : GlobalTheory.T.affine_space_smooth_normal
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:14:46.485569+00:00
-- url     : https://prove2.me/theorems/4fccf29c-4d77-4bc7-9124-48025e6e5ce1
-- title:
--   T: affine space smooth normal
-- statement:
--   The T construction uses the affine space smooth normal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AffineSpaceSmoothNormalStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AffineSpaceSmoothNormalStatement.lean#L6-L7

import Mathlib
import Definitions.hex_d8.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineSpaceSmoothNormal
import Mathlib
import Definitions.hex_f4.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineSpaceSmoothNormalStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.affine_space_smooth_normal : ∀ (X : Scheme.{0}) (K : Type) [Field K] (s : X ⟶ Spec (.of K)), Smooth s → ∀ (V : X.Opens), IsAffineOpen V → IsIntegral V.toScheme → ∀ (ι : Type) [Finite ι], Smooth ((𝔸(ι; V.toScheme) ↘ V.toScheme) ≫ V.ι) ∧ LocallyOfFiniteType ((𝔸(ι; V.toScheme) ↘ V.toScheme) ≫ V.ι) ∧ IsIntegral 𝔸(ι; V.toScheme) ∧ ∀ t : 𝔸(ι; V.toScheme), IsIntegrallyClosed (𝔸(ι; V.toScheme).presheaf.stalk t) := by sorry
