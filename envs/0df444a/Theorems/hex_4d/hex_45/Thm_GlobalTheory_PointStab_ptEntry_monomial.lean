-- Prove2me | Theorems.hex_4d.hex_45.Thm_GlobalTheory_PointStab_ptEntry_monomial
-- name    : GlobalTheory.PointStab.ptEntry_monomial
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T06:36:03.987802+00:00
-- url     : https://prove2.me/theorems/4d452592-5b2b-520d-9716-6c6ab871a162
-- title:
--   Point Stab: pt Entry monomial
-- statement:
--   The Point Stab construction uses the pt Entry monomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnitriangularStabilizerPointMatrixBlockDiagonal.lean#L13-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnitriangularStabilizerPointMatrixBlockDiagonal.lean#L13-L60

import Mathlib
import Definitions.hex_1d.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_Point
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_de.hex_6a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FlagEEqHyperbolic
import Definitions.hex_08.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_RealObj
import Definitions.hex_e9.hex_83.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitriangularStabilizerPointMatrixBlockDiagonal
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PointStab
open Formalism.MainNotions.S

theorem GlobalTheory.PointStab.ptEntry_monomial {K : Type} [Field K] (bs : List (K × ℕ)) (hbs : ∀ b ∈ bs, b.1 ≠ 0) :
    ∃ (σ : ℕ → ℕ) (t : ℕ → K), ∀ a, a < (bs.map Prod.snd).sum →
      σ a < (bs.map Prod.snd).sum ∧ σ (σ a) = a ∧
      Formalism.L2.SG.RealObj.blkOf bs (σ a) = Formalism.L2.SG.RealObj.blkOf bs a ∧ t a ≠ 0 ∧
      ∀ b, b < (bs.map Prod.snd).sum →
        (a ≤ b → Formalism.L2.SG.RealObj.blkOf bs a ≤ Formalism.L2.SG.RealObj.blkOf bs b) ∧
        (Formalism.L2.SG.RealObj.blkOf bs a = Formalism.L2.SG.RealObj.blkOf bs b → a + σ a = b + σ b) ∧
        ptEntry bs a b = if b = σ a then t a else 0 := by sorry
