-- Prove2me | Theorems.hex_86.hex_5c.Thm_GlobalTheory_T_gelfand_kazhdan_local
-- name    : GlobalTheory.T.gelfand_kazhdan_local
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:07:00.786554+00:00
-- url     : https://prove2.me/theorems/865c6881-b772-5949-8636-3c451fabf483
-- title:
--   T: gelfand kazhdan local
-- statement:
--   The T construction uses the gelfand kazhdan local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GelfandKazhdanLocalStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GelfandKazhdanLocalStatement.lean#L8-L9

import Mathlib
import Definitions.hex_9a.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandKazhdanLocal
import Mathlib
import Definitions.hex_3f.hex_21.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_GenericUnlinkedGL_UnlinkedRealize
import Definitions.hex_ac.hex_82.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandKazhdanLocalStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.RgGu
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.gelfand_kazhdan_local : ∀ {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k], GlobalTheory.Published.IrreducibleAdmissibleGL → Zc.Cos.GKLocal k := by sorry
