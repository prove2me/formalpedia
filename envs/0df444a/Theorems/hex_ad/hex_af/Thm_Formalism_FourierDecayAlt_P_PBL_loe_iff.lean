-- Prove2me | Theorems.hex_ad.hex_af.Thm_Formalism_FourierDecayAlt_P_PBL_loe_iff
-- name    : Formalism.FourierDecayAlt.P.PBL.loe_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T18:04:23.602621+00:00
-- url     : https://prove2.me/theorems/adaf4a87-574a-5df3-831b-4cdffc06921b
-- title:
--   PBL: loe iff
-- statement:
--   The PBL construction uses the loe iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LoeZeroOfPsd.lean#L32-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LoeZeroOfPsd.lean#L32-L40

import Definitions.hex_1f.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BlockOfChoices
import Definitions.hex_96.hex_4e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LoeZeroOfPsd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBL
open Formalism.FourierDecayAlt Finset
open scoped ComplexConjugate ComplexOrder InnerProductSpace
noncomputable section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {α : Type}

theorem Formalism.FourierDecayAlt.P.PBL.loe_iff (Y : Finset α) (A B : α → α → ℂ) :
    Loe Y A B ↔ (∀ x ∈ Y, ∀ y ∈ Y, B y x - A y x = conj (B x y - A x y)) ∧
      ∀ c, (PBA.qf Y A c).re ≤ (PBA.qf Y B c).re := by sorry
