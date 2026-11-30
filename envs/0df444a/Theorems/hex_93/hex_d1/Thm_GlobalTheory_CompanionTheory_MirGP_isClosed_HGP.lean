-- Prove2me | Theorems.hex_93.hex_d1.Thm_GlobalTheory_CompanionTheory_MirGP_isClosed_HGP
-- name    : GlobalTheory.CompanionTheory.MirGP.isClosed_HGP
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:28:45.779125+00:00
-- url     : https://prove2.me/theorems/93d1cb60-85db-5e55-b98e-2f3e6dccac3a
-- title:
--   Mir GP: is Closed HGP
-- statement:
--   The Mir GP construction uses the is Closed HGP property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HGPClosed.lean#L11-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HGPClosed.lean#L11-L15

import Mathlib
import Definitions.hex_a7.hex_58.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_LeibnizOrders_LeibnizOrd
import Definitions.hex_cf.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsOpenFixedOfSubgroup
import Definitions.hex_94.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirProjEqOneOfMem
import Definitions.hex_bd.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeviIntegralFacts
import Definitions.hex_ca.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HGPClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MirGP

theorem GlobalTheory.CompanionTheory.MirGP.isClosed_HGP : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (m j : ℕ), IsClosed (MirabolicParabolic k m j : Set (Mir k (m + j))) := by sorry
