-- Prove2me | Theorems.hex_5c.hex_c3.Thm_Formalism_FourierDecayAlt_P_PBF_cast_map_pred
-- name    : Formalism.FourierDecayAlt.P.PBF.cast_map_pred
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T15:56:31.965023+00:00
-- url     : https://prove2.me/theorems/5cc3e5ba-0c88-5c1b-ba4b-3ab214ba1504
-- title:
--   PBF: cast map pred
-- statement:
--   The PBF construction uses the cast map pred property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/FormZeroEqSlotPairingOfLe.lean#L140-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/FormZeroEqSlotPairingOfLe.lean#L140-L142

import Definitions.hex_f4.hex_a7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InsertUnitMatrixZeroApply
import Definitions.hex_01.hex_02.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PictureMemLevelZeroClass
import Definitions.hex_00.hex_8b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FormZeroEqSlotPairingOfLe
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBF
open Finset Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerA Formalism.FourierDecayAlt.Q Formalism.QuantumDeterminants
open scoped ComplexConjugate ComplexOrder
noncomputable section

theorem Formalism.FourierDecayAlt.P.PBF.cast_map_pred {n m : ℕ} (h : n = m) (Q : ∀ k, List (Letter ℂ (Fin k)) → Prop) (u : List (Letter ℂ (Fin n)))
    (hu : Q n u) : Q m (u.map (castL h)) := by sorry
