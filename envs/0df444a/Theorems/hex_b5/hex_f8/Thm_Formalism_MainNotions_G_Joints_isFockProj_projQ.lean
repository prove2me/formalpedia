-- Prove2me | Theorems.hex_b5.hex_f8.Thm_Formalism_MainNotions_G_Joints_isFockProj_projQ
-- name    : Formalism.MainNotions.G.Joints.isFockProj_projQ
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:46:35.828179+00:00
-- url     : https://prove2.me/theorems/b5f8c8b5-a364-58c1-935a-b070e8defe8c
-- title:
--   Joints: is Fock Proj proj Q
-- statement:
--   The Joints construction uses the is Fock Proj proj Q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L1577-L1604
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L1577-L1604

import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints
variable {K : Type} [Field K] [CharZero K] {ι : Type} [Fintype ι] {r : ℕ} [NeZero r] (LL : Letters ι) (S : Set ι)
variable {e : (Fin r → ℤ) → Module.End K (MvPolynomial (ι × Fin r) K)}

theorem Formalism.MainNotions.G.Joints.isFockProj_projQ (sys : DecSys (fun mu => isoSub (glOps K r LL S) mu) e)
    (hV2 : ∀ (G : MvPolynomial (ι × Fin r) K) (th : ℤ),
      (th : WithTop ℤ) ≤ valS LL S G ↔ ∀ mu, e mu G ≠ 0 → th ≤ mu (lastIdx r))
    (hself : ∀ mu (F G : MvPolynomial (ι × Fin r) K), fock (e mu F) G = fock F (e mu G)) (d : ι → ℕ) (th : ℤ) :
    Formalism.MainNotions.PlaneGramData.IsFockProj d (Formalism.MainNotions.PlaneGramData.AK (K := K) (r := r) LL S d th)
      (sys.projQ fun mu => th ≤ mu (lastIdx r)) := by sorry
