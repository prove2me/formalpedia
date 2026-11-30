-- Prove2me | Theorems.hex_c4.hex_b4.Thm_GlobalTheory_CompanionTheory_KmTop_isCompact_Km
-- name    : GlobalTheory.CompanionTheory.KmTop.isCompact_Km
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T05:31:53.529443+00:00
-- url     : https://prove2.me/theorems/c4b4a40f-b55e-53fa-9329-8d5ccae64ce3
-- title:
--   Km Top: is Compact Km
-- statement:
--   The Km Top construction uses the is Compact Km property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsCompactKm.lean#L75-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsCompactKm.lean#L75-L79

import Mathlib
import Definitions.hex_10.hex_bb.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_SquareIntegrableTempered_CentredSegments_IrreducibleUnif
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_df.hex_63.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__StandardFunctorsFiniteLength_93eb2991d501e04b
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_ee.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCompactKm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology ValuativeRel Matrix GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KmTop
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.CompanionTheory.KmTop.isCompact_Km (N m : ℕ) : IsCompact (Zls.Km k N m : Set (GL (Fin N) k)) := by sorry
