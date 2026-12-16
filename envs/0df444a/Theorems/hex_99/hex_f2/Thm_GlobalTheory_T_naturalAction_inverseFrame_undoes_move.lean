-- Prove2me | Theorems.hex_99.hex_f2.Thm_GlobalTheory_T_naturalAction_inverseFrame_undoes_move
-- name    : GlobalTheory.T.naturalAction_inverseFrame_undoes_move
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T15:05:37.643395+00:00
-- url     : https://prove2.me/theorems/99f218cd-9de6-55e1-afd6-30262f81ab90
-- title:
--   T: natural Action inverse Frame undoes move
-- statement:
--   The T construction uses the natural Action inverse Frame undoes move property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NaturalActionInverseFrameUndoesMoveStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NaturalActionInverseFrameUndoesMoveStatement.lean#L7-L8

import Mathlib
import Definitions.hex_76.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NaturalActionInverseFrameUndoesMove
import Definitions.hex_d7.hex_05.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RkLe
import Definitions.hex_42.hex_29.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NaturalActionInverseFrameUndoesMoveStatement
import Theorems.hex_7e.hex_dc.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_fd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.MainNotions Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F Formalism.L2.KerInert Formalism.UG Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.L2.KerInert.SecondKernelProjection Formalism.L2.KerInert.QuadraticBaseChangeGL3 Formalism.L2.KerInert.SecondKernelDifference Formalism.L2.KerInert.SecondKernelHermitian GlobalTheory.TwV.DelA
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.naturalAction_inverseFrame_undoes_move : ∀ {p : ℕ} [Fact p.Prime] (X : Sys p) (D : D7) (pos : (Σ v : X.Pl, Fin (X.G.P.n' v)) ≃ D.what₂.Tau) (fd : FData X D) (j : ℕ) (La : X.Lt j) (G : (X.Pj j).Xsp), (X.Pj j).natAct (glInv X j (BOf fd j La)) (gmOf fd j La G) = G := by sorry
