-- Prove2me | Theorems.hex_94.hex_eb.Thm_P2M_GlobalTheory_CompanionTheory_LeibOrd_chain_top__efa541cbbe92
-- name    : P2M_GlobalTheory_CompanionTheory_LeibOrd_chain_top__efa541cbbe92
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:01:33.295699+00:00
-- url     : https://prove2.me/theorems/94eb8c0f-0268-563d-b134-424b942dfba9
-- title:
--   P2 M Global Theory Companion Theory Leib Ord chain top  efa541cbbe92: P2 M Global Theory Companion Theory Leib Ord chain top  efa541cbbe92
-- statement:
--   The P2 M Global Theory Companion Theory Leib Ord chain top  efa541cbbe92 construction uses the P2 M Global Theory Companion Theory Leib Ord chain top  efa541cbbe92 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SubsingletonOfGiso.lean#L272-L275
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SubsingletonOfGiso.lean#L272-L275

import Mathlib
import Definitions.hex_11.hex_49.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_LeibnizOrders_PhiPG0
import Definitions.hex_d9.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicPsiMinusExactStatement
import Definitions.hex_f4.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicPhiMinusExactStatement
import Definitions.hex_51.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothPhiMinusStatement
import Definitions.hex_29.hex_21.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothPsiMinusStatement
import Definitions.hex_db.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSmoothSmInd
import Definitions.hex_7a.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubsingletonOfGiso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LeibOrd
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n : ℕ} {R R' : ℕ → GRep k n → Prop} {Z Z' : ℕ → Prop}

theorem P2M_GlobalTheory_CompanionTheory_LeibOrd_chain_top__efa541cbbe92 {a : ℕ} {X : GRep k n} (ht : Top R Z a X) (d : ℕ) (hZ : ∀ c, a + 1 ≤ c → c < a + 1 + d → Z c) :
    Chain R Z a (a + 1 + d) X := by sorry

alias «GlobalTheory».«CompanionTheory».«LeibOrd».«chain_top'» := P2M_GlobalTheory_CompanionTheory_LeibOrd_chain_top__efa541cbbe92
