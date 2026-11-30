-- Prove2me | Theorems.hex_88.hex_16.Thm_GlobalTheory_DetExpP_exists_svd_equiv
-- name    : GlobalTheory.DetExpP.exists_svd_equiv
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:13:43.490351+00:00
-- url     : https://prove2.me/theorems/88168ad0-bd18-5085-811b-e0332ed45a89
-- title:
--   Det Exp P: exists svd equiv
-- statement:
--   The Det Exp P construction uses the exists svd equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CoshProductDet.lean#L12-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CoshProductDet.lean#L12-L36

import Mathlib
import Definitions.hex_0f.hex_8b.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SingularValueFrame
import Definitions.hex_c4.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsSvd
import Definitions.hex_33.hex_67.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasDerivAtLogCosh
import Definitions.hex_52.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockDerivedActionsTensorMembers
import Definitions.hex_98.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoshProductDet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open Matrix GlobalTheory.IndefiniteRowSideFullHecke.RealRankSubgroupMembership
open GlobalTheory GlobalTheory.DetExpP

theorem GlobalTheory.DetExpP.exists_svd_equiv {m k : Type} [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k] {p q : ℕ}
    (fm : m ≃ Fin p) (fk : k ≃ Fin q) (B : Matrix m k ℂ) :
    ∃ U ∈ Matrix.unitaryGroup m ℂ, ∃ V ∈ Matrix.unitaryGroup k ℂ,
      B = U * Matrix.of (fun a b => if ((fm a : ℕ) = (fk b : ℕ)) then
        (((Matrix.toEuclideanLin B).singularValues (fm a) : ℝ) : ℂ) else 0) * Vᴴ := by sorry
