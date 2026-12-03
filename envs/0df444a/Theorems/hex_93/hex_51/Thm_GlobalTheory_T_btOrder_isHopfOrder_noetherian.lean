-- Prove2me | Theorems.hex_93.hex_51.Thm_GlobalTheory_T_btOrder_isHopfOrder_noetherian
-- name    : GlobalTheory.T.btOrder_isHopfOrder_noetherian
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T18:36:22.551133+00:00
-- url     : https://prove2.me/theorems/93517529-ced1-5e31-8f19-31d0c7fcdf05
-- title:
--   T: bt Order is Hopf Order noetherian
-- statement:
--   The T construction uses the bt Order is Hopf Order noetherian property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/BtOrderIsHopfOrderNoetherianStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/BtOrderIsHopfOrderNoetherianStatement.lean#L11-L12

import Mathlib
import Definitions.hex_88.hex_71.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BtOrderIsHopfOrderNoetherian
import Mathlib
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_38.hex_4e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsUnitFormLocalizationEtaleNbhd
import Definitions.hex_28.hex_0a.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_Models
import Definitions.hex_ce.hex_26.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_DualOrder
import Definitions.hex_34.hex_97.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BtOrderIsHopfOrderNoetherianStatement
import Theorems.hex_d4.hex_1b.Thm_GlobalTheory_CompanionTheory_Relay_btOrder_isHopfOrder_noetherian

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open GlobalTheory.CompanionTheory.Ar.BT GroundTheory.PAdicHodge
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.btOrder_isHopfOrder_noetherian : ∀ (R : Type) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [IsNoetherianRing R] (T : Type) [CommGroup T] [Finite T] (Γ : QFGroup R T), IsHopfOrder (Γ.btOrder ⊤) := by sorry
