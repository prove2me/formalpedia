-- Prove2me | Theorems.hex_87.hex_29.Thm_GRHReadable_New_Data_CriticalPair_integralAlgebraicPart_insert
-- name    : GRHReadable.New.Data.CriticalPair.integralAlgebraicPart_insert
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-12-10T01:00:54.673095+00:00
-- url     : https://prove2.me/theorems/87298d74-256c-5d97-8d58-1b3831f6e04a
-- title:
--   GRHReadable.New.Data.CriticalPair.integralAlgebraicPart_insert: intermediate lemma of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   An intermediate lemma of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The statement and its proof are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `GRHReadable.Finset.GRHReadable.Matrix.GRHReadable.New.GRHReadable.New.AlgHeckeChar.GRHReadable.New.AutChar.GRHReadable.New.AutChar.HasWeight.GRHReadable.New.Data.GRHReadable.New.HeckeChar.GRHReadable.New.Rows.GRHReadable.New.WeilData.GRHReadable.New.Data.CriticalPair`, with `open GRHReadable`, `open _root_.GRHReadable.New _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.Complex _root_.GRHReadable.New.Rows _root_.GRHReadable.New.WeilData _root_.GRHReadable.New.HeckeChar _root_.GRHReadable.New.Data _root_.GRHReadable.New.AlgHeckeChar _root_.GRHReadable.New.AutChar _root_.GRHReadable.New.AutChar.HasWeight _root_.Unitary`, `open scoped _root_.Classical in`):
--
--   ```lean
--   lemma integralAlgebraicPart_insert {p : D.CriticalPair} {n : Type} [Fintype n] [DecidableEq n]
--       (H : p.HasLiftRank n) {ϑ ϑ' : D.TameChar} {v : FinPlace D.E}
--       (hv : v ∉ ϑ.Q) (hQ : ϑ'.Q = insert v ϑ.Q) (hχ : ϑ'.toAutChar = ϑ.toAutChar) :
--       integralAlgebraicPart H ϑ' = integralAlgebraicPart H ϑ * ∏ ε : ℤˣ,
--         (1 - (p.character * ϑ.toAutChar).baseChange.atUniformizer v ^ ε.val / v.q ^ p.z)
--   ```
--
--   **Definitions.** The statement is written with `GRHReadable.New.FinPlace`, `GRHReadable.New.instStarRing𝔸f`, `GRHReadable.New.𝔸`, `GRHReadable.New.𝔸f` and `GRHReadable.New.FinPlace.q` (definitions bundle `GRHReadableT000` of this split); `GRHReadable.New.AutChar`, `GRHReadable.New.CMType`, `GRHReadable.New.HeckeChar`, `GRHReadable.New.charsTrivialOnPrincipal` and `GRHReadable.New.AutChar.baseChange` (definitions bundle `GRHReadableT005` of this split); `GRHReadable.New.Parameters` (definitions bundle `GRHReadableT010` of this split); `GRHReadable.New.HeckeChar.atUniformizer` (definitions bundle `GRHReadableT022` of this split); `GRHReadable.New.Parameters.instCMTypeE` (definitions bundle `GRHReadableT027` of this split); `GRHReadable.New.Data`, `GRHReadable.New.Data.E` and `GRHReadable.New.Data.TameChar` (definitions bundle `GRHReadableT126` of this split); `GRHReadable.New.Data.CriticalPair` and `GRHReadable.New.Data.CriticalPair.HasLiftRank` (definitions bundle `GRHReadableT144` of this split); `GRHReadable.New.Data.CriticalPair.integralAlgebraicPart` (definitions bundle `GRHReadableT158` of this split).
--
--   **Used by.** The proofs of `GRHReadable_New_Data_CriticalPair_exists_isTwistMeasure` and `GRHReadable.New.Selmer.exists_stickelbergerSystem_ellVal_ratio_le` of this split import it.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0

import Mathlib
import Definitions.hex_b8.hex_cc.Def_GRHReadableT158

section

attribute [-instance] _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New end GRHReadable.New
namespace GRHReadable.New.AlgHeckeChar end GRHReadable.New.AlgHeckeChar
namespace GRHReadable.New.AutChar end GRHReadable.New.AutChar
namespace GRHReadable.New.AutChar.HasWeight end GRHReadable.New.AutChar.HasWeight
namespace GRHReadable.New.Data end GRHReadable.New.Data
namespace GRHReadable.New.HeckeChar end GRHReadable.New.HeckeChar
namespace GRHReadable.New.Rows end GRHReadable.New.Rows
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable

open _root_.GRHReadable.New _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.Complex _root_.GRHReadable.New.Rows _root_.GRHReadable.New.WeilData _root_.GRHReadable.New.HeckeChar _root_.GRHReadable.New.Data _root_.GRHReadable.New.AlgHeckeChar _root_.GRHReadable.New.AutChar _root_.GRHReadable.New.AutChar.HasWeight _root_.Unitary

namespace New.Data.CriticalPair

variable {P : Parameters} {D : Data P}

open scoped _root_.Classical in
lemma integralAlgebraicPart_insert {p : D.CriticalPair} {n : Type} [Fintype n] [DecidableEq n]
    (H : p.HasLiftRank n) {ϑ ϑ' : D.TameChar} {v : FinPlace D.E}
    (hv : v ∉ ϑ.Q) (hQ : ϑ'.Q = insert v ϑ.Q) (hχ : ϑ'.toAutChar = ϑ.toAutChar) :
    integralAlgebraicPart H ϑ' = integralAlgebraicPart H ϑ * ∏ ε : ℤˣ,
      (1 - (p.character * ϑ.toAutChar).baseChange.atUniformizer v ^ ε.val / v.q ^ p.z) := by
  sorry

end New.Data.CriticalPair
end GRHReadable
end
