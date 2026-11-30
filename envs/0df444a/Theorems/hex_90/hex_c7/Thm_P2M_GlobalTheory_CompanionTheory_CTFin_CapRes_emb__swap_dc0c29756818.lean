-- Prove2me | Theorems.hex_90.hex_c7.Thm_P2M_GlobalTheory_CompanionTheory_CTFin_CapRes_emb__swap_dc0c29756818
-- name    : P2M_GlobalTheory_CompanionTheory_CTFin_CapRes_emb__swap_dc0c29756818
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:12:09.37517+00:00
-- url     : https://prove2.me/theorems/90c7c4ec-2675-50c3-a4e5-72a94e697abe
-- title:
--   P2 M Global Theory Companion Theory CTFin Cap Res emb  swap dc0c29756818: P2 M Global Theory Companion Theory CTFin Cap Res emb  swap dc0c29756818
-- statement:
--   The P2 M Global Theory Companion Theory CTFin Cap Res emb  swap dc0c29756818 construction uses the P2 M Global Theory Companion Theory CTFin Cap Res emb  swap dc0c29756818 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CapelliAuxiliaryStatement.lean#L24-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CapelliAuxiliaryStatement.lean#L24-L31

import Mathlib
import Definitions.hex_94.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CapS
import Definitions.hex_db.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CapelliAuxiliaryStatement
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans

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

theorem P2M_GlobalTheory_CompanionTheory_CTFin_CapRes_emb__swap_dc0c29756818 {R : Type} [CommRing R] (e : Fin a ⊕ Fin b ≃ Fin n) (g₁ : GL (Fin a) R) (g₂ : GL (Fin b) R) :
    GlobalTheory.SmGL.emb₂ R ((Equiv.sumComm (Fin b) (Fin a)).trans e) (g₂, g₁) = GlobalTheory.SmGL.emb₂ R e (g₁, g₂) := by sorry

alias «GlobalTheory».«CompanionTheory».«CTFin».«CapRes».«emb₂_swap» := P2M_GlobalTheory_CompanionTheory_CTFin_CapRes_emb__swap_dc0c29756818
