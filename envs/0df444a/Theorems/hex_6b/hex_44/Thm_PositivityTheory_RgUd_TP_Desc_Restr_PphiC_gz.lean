-- Prove2me | Theorems.hex_6b.hex_44.Thm_PositivityTheory_RgUd_TP_Desc_Restr_PphiC_gz
-- name    : PositivityTheory.RgUd.TP.Desc.Restr.PphiC.gz
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:55:49.967323+00:00
-- url     : https://prove2.me/theorems/6b44133b-4821-5697-b471-72872fb4f94b
-- title:
--   Pphi C: gz
-- statement:
--   The Pphi C construction uses the gz property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/TwistedPieces/FiniteDimensionalDescent/RestrictedCharpolys/PowCardEqZero.lean#L79-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/TwistedPieces/FiniteDimensionalDescent/RestrictedCharpolys/PowCardEqZero.lean#L79-L103

import Definitions.hex_4a.hex_9e.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_RestrictedCharpolys_ContinuousEF
import Definitions.hex_ab.hex_11.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_RestrictedCharpolys_PowCardEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Polynomial
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Desc PositivityTheory.RgUd.TP.Desc.Restr PositivityTheory.RgUd.TP.Desc.Restr.PphiC
open PositivityTheory.RgUd.T PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Desc PositivityTheory.RgUd.TP.Desc.Restr PositivityTheory.RgUd.TP.Desc.Restr.PphiA
  PositivityTheory.RgUd.TP.Desc.Restr.PphiB
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {p c d : ℕ} [Fact p.Prime] [CharP k p] (B : FB k (p ^ c) d) {n : ℕ}
omit [ValuativeRel k] [IsNonarchimedeanLocalField k]

theorem PositivityTheory.RgUd.TP.Desc.Restr.PphiC.gz (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)) (g' : GL (Fin (n * d)) k) :
    g' ∈ Gz (Z' B Z) ↔ ∃ g ∈ Gz Z, φ B g.val = g'.val := by sorry
