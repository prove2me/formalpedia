-- Prove2me | Theorems.hex_da.hex_b0.Thm_GlobalTheory_CompanionTheory_GenGK_gkLocal_gen
-- name    : GlobalTheory.CompanionTheory.GenGK.gkLocal_gen
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T06:48:36.462548+00:00
-- url     : https://prove2.me/theorems/dab0e414-9160-500e-9095-ac1335b20288
-- title:
--   Gen GK: gk Local gen
-- statement:
--   The Gen GK construction uses the gk Local gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GelfandKazhdanLocal.lean#L9-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GelfandKazhdanLocal.lean#L9-L11

import Mathlib
import Definitions.hex_3f.hex_21.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_GenericUnlinkedGL_UnlinkedRealize
import Definitions.hex_de.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalLanglandsOfIrreducibleAdmissible
import Definitions.hex_9a.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandKazhdanLocal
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GenGK

theorem GlobalTheory.CompanionTheory.GenGK.gkLocal_gen : ∀ {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k],
    GlobalTheory.Published.IrreducibleAdmissibleGL → Zc.Cos.GKLocal k := by sorry
