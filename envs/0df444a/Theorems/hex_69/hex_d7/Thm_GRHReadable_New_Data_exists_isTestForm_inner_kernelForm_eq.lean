-- Prove2me | Theorems.hex_69.hex_d7.Thm_GRHReadable_New_Data_exists_isTestForm_inner_kernelForm_eq
-- name    : GRHReadable.New.Data.exists_isTestForm_inner_kernelForm_eq
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-12-10T01:01:27.679805+00:00
-- url     : https://prove2.me/theorems/69d7bcd8-1e32-5e1d-a2d9-5c4180ebb725
-- title:
--   GRHReadable.New.Data.exists_isTestForm_inner_kernelForm_eq: intermediate lemma of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   An intermediate lemma of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The statement and its proof are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `GRHReadable.Finset.GRHReadable.Matrix.GRHReadable.Nat.GRHReadable.New.AutChar.GRHReadable.New.Data.CriticalPair.GRHReadable.New.Exchange.GRHReadable.New.LValueData.GRHReadable.New.LevelPlaces.GRHReadable.New.Rows.GRHReadable.New.Selmer.GRHReadable.New.Data`, with `open GRHReadable`, `open _root_.GRHReadable.Matrix _root_.Matrix _root_.Fintype _root_.Real _root_.GRHReadable.Finset _root_.Finset _root_.IsUltrametricDist _root_.GRHReadable.New.Rows _root_.GRHReadable.New.LValueData _root_.Submodule _root_.GRHReadable.New.Data.CriticalPair _root_.GRHReadable.New.Exchange _root_.GRHReadable.New.AutChar`, `open _root_.MvPolynomial _root_.Ideal.Quotient _root_.GRHReadable.New.Selmer _root_.GRHReadable.Nat _root_.Nat _root_.Finset.Nat _root_.GRHReadable.New.LevelPlaces in`):
--
--   ```lean
--   theorem exists_isTestForm_inner_kernelForm_eq {l : ℕ} [Fact l.Prime]
--       (hq : q.HasEmptyRow (Fin (2 * p.z - 20))) (hq₂ : q₂.HasEmptyRow (Fin 4))
--       (hq₃ : q₃.HasEmptyRow (Fin 4)) {j : ℕ}
--       {α : NumberField.InfinitePlace D.E × Fin 12 × Unit →₀ ℕ} {χ : AutChar D.E} [PadicPlace l]
--       (hp : p.IsMainPair j) (ϑ : D.Twist) (hl : l.Coprime ϑ.normQ)
--       (x₀ : Matrix (Fin 12) Unit ((lValueData hp.hasLiftRank ϑ).levelModulus 1 false).ResidueRing)
--       (hα : ∀ τ : NumberField.InfinitePlace D.E,
--         ∑ i : Fin 12, α (τ, i, ()) = (lValueData hp.hasLiftRank ϑ).rowLength τ)
--       (h_char : χ * ((lValueData hq₂.hasLiftRank ϑ).descentPair.charV *
--           (lValueData hq₃.hasLiftRank .one).descentPair.charV) *
--             (lValueData hq.hasLiftRank .one).descentPair.charV =
--         (lValueData hp.hasLiftRank ϑ).descentPair.charV) :
--       let X : LValueData D.E (RankOneIndex p.z) := lValueData hp.hasLiftRank ϑ
--       let u : D.TameChar := TameChar.one
--       ∃ Ξ : X.descentPair.FormV,
--
--         (∀ g : Gf D.E Unit,
--           inner ℂ Ξ (X.kernelForm g) *
--               (stdClassSum X.chosenLevel 1 ^ 3 * P.vacuumScale D.towerExp ^ (2 * p.z - 20 + 8)) =
--             (∏ τ : NumberField.InfinitePlace D.E, (X.rowLength τ)! : ℕ) /
--               α.prod (fun _ (k : ℕ) ↦ (k ! : ℂ)) * q.integralAlgebraicPart hq.hasLiftRank u *
--               q₃.integralAlgebraicPart hq₃.hasLiftRank u *
--               q₂.integralAlgebraicPart hq₂.hasLiftRank ϑ *
--               modKernel (stdSpace D.E Unit) (stdSpace D.E (Fin 12)) 1 χ (X.levelModulus 1 false)
--                 (Pi.single x₀ 1) (monomial α 1) (1, g) (1, 1)) ∧
--
--         X.descentPair.IsTestForm l Ξ
--   ```
--
--   **Definitions.** The statement is written with `GRHReadable.New.GInf`, `GRHReadable.New.Gf`, `GRHReadable.New.USign`, `GRHReadable.New.instStarRing𝔸f`, `GRHReadable.New.𝔸` and `GRHReadable.New.𝔸f` (definitions bundle `GRHReadableT000` of this split); `GRHReadable.New.PadicPlace` (definitions bundle `GRHReadableT002` of this split); `GRHReadable.New.AutChar`, `GRHReadable.New.CMType`, `GRHReadable.New.charsTrivialOnPrincipal` and `GRHReadable.New.stdSpace` (definitions bundle `GRHReadableT005` of this split); `GRHReadable.New.Parameters` (definitions bundle `GRHReadableT010` of this split); `GRHReadable.New.Parameters.instCMTypeE` (definitions bundle `GRHReadableT027` of this split); `GRHReadable.New.Modulus.ResidueRing` (definitions bundle `GRHReadableT076` of this split); `GRHReadable.New.Parameters.instWeilDataE` (definitions bundle `GRHReadableT078` of this split); `GRHReadable.New.Modulus.instDecidableEqResidueRing` (definitions bundle `GRHReadableT093` of this split); `GRHReadable.New.modKernel` (definitions bundle `GRHReadableT107` of this split); `GRHReadable.New.Data`, `GRHReadable.New.Data.E`, `GRHReadable.New.Data.TameChar` and `GRHReadable.New.Parameters.vacuumScale` (definitions bundle `GRHReadableT126` of this split); `GRHReadable.New.descentResidueLevel`, `GRHReadable.New.stdClassSum`, `GRHReadable.New.DescentPair.FormV`, `GRHReadable.New.DescentPair.charV`, `GRHReadable.New.DescentPair.columnCount`, `GRHReadable.New.DescentPair.detExp`, `GRHReadable.New.DescentPair`, `GRHReadable.New.DescentPair.residueLevelChar`, `GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm` and `GRHReadable.New.LevelPlaces.levelModulus` (definitions bundle `GRHReadableT127` of this split); `GRHReadable.New.LValueData`, `GRHReadable.New.Data.CriticalPair`, `GRHReadable.New.Data.Twist`, `GRHReadable.New.LValueData.chosenLevel`, `GRHReadable.New.LValueData.descentPair`, `GRHReadable.New.LValueData.kernelForm`, `GRHReadable.New.Data.CriticalPair.lValueData`, `GRHReadable.New.Data.TameChar.normQ` and `GRHReadable.New.Data.TameChar.one` (definitions bundle `GRHReadableT144` of this split); `GRHReadable.New.DescentPair.IsTestForm` and `GRHReadable.New.LevelPlaces.instInnerProductSpaceComplexLevelForm` (definitions bundle `GRHReadableT145` of this split); `GRHReadable.New.Data.RankOneIndex`, `GRHReadable.New.Data.CriticalPair.HasEmptyRow`, `GRHReadable.New.Data.CriticalPair.IsMainPair`, `GRHReadable.New.Data.CriticalPair.integralAlgebraicPart` and `GRHReadable.New.Data.CriticalPair.HasEmptyRow.hasLiftRank` (definitions bundle `GRHReadableT158` of this split).
--
--   **Used by.** The proof of `GRHReadable.New.Data.exists_isTestForm_le_norm_inner_trivialLift` of this split imports it.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0

import Mathlib
import Definitions.hex_b8.hex_cc.Def_GRHReadableT158

section

attribute [-instance] _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.New.AutChar end GRHReadable.New.AutChar
namespace GRHReadable.New.Data.CriticalPair end GRHReadable.New.Data.CriticalPair
namespace GRHReadable.New.Exchange end GRHReadable.New.Exchange
namespace GRHReadable.New.LValueData end GRHReadable.New.LValueData
namespace GRHReadable.New.LevelPlaces end GRHReadable.New.LevelPlaces
namespace GRHReadable.New.Rows end GRHReadable.New.Rows
namespace GRHReadable.New.Selmer end GRHReadable.New.Selmer
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable

noncomputable section

namespace New.Data

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Fintype _root_.Real _root_.GRHReadable.Finset _root_.Finset _root_.IsUltrametricDist _root_.GRHReadable.New.Rows _root_.GRHReadable.New.LValueData _root_.Submodule _root_.GRHReadable.New.Data.CriticalPair _root_.GRHReadable.New.Exchange _root_.GRHReadable.New.AutChar

variable {P : Parameters} {D : Data P}

section Seesaw

variable {p q q₂ q₃ : D.CriticalPair}

seal Finset.sum Finset.prod Finset.univ in
open _root_.MvPolynomial _root_.Ideal.Quotient _root_.GRHReadable.New.Selmer _root_.GRHReadable.Nat _root_.Nat _root_.Finset.Nat _root_.GRHReadable.New.LevelPlaces in
theorem exists_isTestForm_inner_kernelForm_eq {l : ℕ} [Fact l.Prime]
    (hq : q.HasEmptyRow (Fin (2 * p.z - 20))) (hq₂ : q₂.HasEmptyRow (Fin 4))
    (hq₃ : q₃.HasEmptyRow (Fin 4)) {j : ℕ}
    {α : NumberField.InfinitePlace D.E × Fin 12 × Unit →₀ ℕ} {χ : AutChar D.E} [PadicPlace l]
    (hp : p.IsMainPair j) (ϑ : D.Twist) (hl : l.Coprime ϑ.normQ)
    (x₀ : Matrix (Fin 12) Unit ((lValueData hp.hasLiftRank ϑ).levelModulus 1 false).ResidueRing)
    (hα : ∀ τ : NumberField.InfinitePlace D.E,
      ∑ i : Fin 12, α (τ, i, ()) = (lValueData hp.hasLiftRank ϑ).rowLength τ)
    (h_char : χ * ((lValueData hq₂.hasLiftRank ϑ).descentPair.charV *
        (lValueData hq₃.hasLiftRank .one).descentPair.charV) *
          (lValueData hq.hasLiftRank .one).descentPair.charV =
      (lValueData hp.hasLiftRank ϑ).descentPair.charV) :
    let X : LValueData D.E (RankOneIndex p.z) := lValueData hp.hasLiftRank ϑ
    let u : D.TameChar := TameChar.one
    ∃ Ξ : X.descentPair.FormV,

      (∀ g : Gf D.E Unit,
        inner ℂ Ξ (X.kernelForm g) *
            (stdClassSum X.chosenLevel 1 ^ 3 * P.vacuumScale D.towerExp ^ (2 * p.z - 20 + 8)) =
          (∏ τ : NumberField.InfinitePlace D.E, (X.rowLength τ)! : ℕ) /
            α.prod (fun _ (k : ℕ) ↦ (k ! : ℂ)) * q.integralAlgebraicPart hq.hasLiftRank u *
            q₃.integralAlgebraicPart hq₃.hasLiftRank u *
            q₂.integralAlgebraicPart hq₂.hasLiftRank ϑ *
            modKernel (stdSpace D.E Unit) (stdSpace D.E (Fin 12)) 1 χ (X.levelModulus 1 false)
              (Pi.single x₀ 1) (monomial α 1) (1, g) (1, 1)) ∧

      X.descentPair.IsTestForm l Ξ := by
  sorry

end Seesaw

end New.Data

end
end GRHReadable
end
