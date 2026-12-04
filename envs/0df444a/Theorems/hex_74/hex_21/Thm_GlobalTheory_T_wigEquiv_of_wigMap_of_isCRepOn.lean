-- Prove2me | Theorems.hex_74.hex_21.Thm_GlobalTheory_T_wigEquiv_of_wigMap_of_isCRepOn
-- name    : GlobalTheory.T.wigEquiv_of_wigMap_of_isCRepOn
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T18:02:44.609729+00:00
-- url     : https://prove2.me/theorems/7421816a-681f-5e63-b979-bc710fd549d5
-- title:
--   T: wig Equiv of wig Map of is CRep On
-- statement:
--   The T construction uses the wig Equiv of wig Map of is CRep On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/WeylGroupActions/WignerMapContinuousRepStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/WeylGroupActions/WignerMapContinuousRepStatement.lean#L8-L9

import Mathlib
import Definitions.hex_51.hex_a9.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_WeylGroupActions_WignerMapContinuousRep
import Definitions.hex_43.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ShiftAtRExistsEq
import Definitions.hex_7e.hex_ba.Def_Formalism_HermitianCurvature_FrameExists2
import Definitions.hex_95.hex_a9.Def_Development_AbelianVarietyTheory_Definitions_Jets_WigMap
import Definitions.hex_f1.hex_cc.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_WeylGroupActions_WignerMapContinuousRepStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.CutBP2 Formalism.FourierDecayAlt.P.CutBPEq Matrix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.wigEquiv_of_wigMap_of_isCRepOn : ∀ (Wq : Type) [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] (Wq' : Type) [NormedAddCommGroup Wq'] [InnerProductSpace ℂ Wq'] (k r : ℕ) (z z' : (Fin (2 * r + k + 1) → ℂ)) (π' : B.Mat k r → (Wq →L[ℂ] Wq)) (π'' : B.Mat k r → (Wq' →L[ℂ] Wq')) (d : ℕ) (A : (Fin (2 * r + k + 1) → ℂ) → (Wq' →L[ℂ] Wq)), inWb k r z → 0 < Tz k r z → inWb k r z' → 0 < Tz k r z' → GlobalTheory.WigSh.WigMap k r z' π'' π' d A → IsCRepOn (UWset k r z') π'' → WigEquiv z z' π' π'' (fun g => A (GlobalTheory.WigSh.omg k r z z' (g))) := by sorry
