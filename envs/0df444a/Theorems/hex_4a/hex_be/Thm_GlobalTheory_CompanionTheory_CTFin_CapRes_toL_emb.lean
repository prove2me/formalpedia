-- Prove2me | Theorems.hex_4a.hex_be.Thm_GlobalTheory_CompanionTheory_CTFin_CapRes_toL_emb
-- name    : GlobalTheory.CompanionTheory.CTFin.CapRes.toL_emb
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:38:21.329687+00:00
-- url     : https://prove2.me/theorems/4abe5d9e-b789-5e6f-8d00-c130b853c8f9
-- title:
--   Cap Res: to L emb
-- statement:
--   The Cap Res construction uses the to L emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CapelliAuxiliaryStatement.lean#L63-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CapelliAuxiliaryStatement.lean#L63-L70

import Mathlib
import Definitions.hex_94.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CapS
import Definitions.hex_db.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CapelliAuxiliaryStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep MeasureTheory PositivityTheory.Affgl GlobalTheory.CompanionTheory.CTFin Matrix Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CTFin GlobalTheory.CompanionTheory.CTFin.CapRes
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a b n : ℕ}

theorem GlobalTheory.CompanionTheory.CTFin.CapRes.toL_emb (e : Fin a ⊕ Fin b ≃ Fin n) (y : GL (Fin a) (Cinf E)) :
    toL (GlobalTheory.SmGL.emb₂ (Cinf E) e (y, 1)).val = shift e (toL y.val) := by sorry
