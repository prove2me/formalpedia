-- Prove2me | Theorems.hex_87.hex_21.Thm_Formalism_L2_Ker_lc_member_le
-- name    : Formalism.L2.Ker.lc_member_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:16:42.355205+00:00
-- url     : https://prove2.me/theorems/8721c50a-61ad-55da-836e-5d82ed34b37d
-- title:
--   Ker: lc member le
-- statement:
--   The Ker construction uses the lc member le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/LowerTieChain.lean#L420-L448
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/LowerTieChain.lean#L420-L448

import Mathlib
import Definitions.hex_1b.hex_ac.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_InterlaceDifferenceShiftInvariant
import Definitions.hex_39.hex_e7.Def_Formalism_LocalToGlobal_LatticeGeometry_GeometryDefinitions_TensorFockHolds
import Definitions.hex_dc.hex_59.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LowerTieChain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Col.Br Formalism.GradedWeylDivisibility Formalism.REAL
open Formalism.MainNotions.product_first_zeroth_parts
variable {D : Formalism.BasicNotions.D7} {u : D.what₂.Word}

theorem Formalism.L2.Ker.lc_member_le (hI : (D.fm u).SgInterlace) (g : D.what₂.Tau → GL (Fin (D.R.N D.R.m - 1)) ℂ)
    (p : MvPolynomial (D.what₂.Tau × Fin (D.R.N D.R.m) × Fin (D.R.N D.R.m)) ℂ) (hp : p ∈ CSpan ((D.fm u).lam D.R.m)) :
    (nfAll (D.fm u).sg (blk (fun τ => sqAct ℂ _ (sgTr D u τ) (g τ)) (brTen D u p))
      (blk (fun τ => sqAct ℂ _ (sgTr D u τ) (g τ)) (brTen D u p))).re ≤
      lowerNormConst D u * (nfAll ((D.fm u).lam D.R.m) (blk (fun τ => sqAct ℂ _ (lamTr D u τ) (gFull D u (g τ))) p)
        (blk (fun τ => sqAct ℂ _ (lamTr D u τ) (gFull D u (g τ))) p)).re := by sorry
