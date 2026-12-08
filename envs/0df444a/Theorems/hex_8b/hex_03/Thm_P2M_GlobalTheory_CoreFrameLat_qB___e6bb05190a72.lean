-- Prove2me | Theorems.hex_8b.hex_03.Thm_P2M_GlobalTheory_CoreFrameLat_qB___e6bb05190a72
-- name    : P2M_GlobalTheory_CoreFrameLat_qB___e6bb05190a72
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T00:50:02.746783+00:00
-- url     : https://prove2.me/theorems/8b037535-469a-5d9d-bf4f-95f3e02e9e88
-- title:
--   P2 M Global Theory Core Frame Lat q B   e6bb05190a72: P2 M Global Theory Core Frame Lat q B   e6bb05190a72
-- statement:
--   The P2 M Global Theory Core Frame Lat q B   e6bb05190a72 construction uses the P2 M Global Theory Core Frame Lat q B   e6bb05190a72 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/RatMulVecSec.lean#L31-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/RatMulVecSec.lean#L31-L36

import Mathlib
import Definitions.hex_ef.hex_12.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCombAt
import Definitions.hex_95.hex_45.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_CombAtSingleZero
import Definitions.hex_a9.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_OrthDecSumLatticeSelfDual
import Definitions.hex_c4.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsLocalModelSliceSourceLine
import Definitions.hex_ac.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RatMulVecSec
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.FinPl
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CoreFrameLat
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem P2M_GlobalTheory_CoreFrameLat_qB___e6bb05190a72 {p : GlobalTheory.LocMod.Place D k} {ρ : ℕ} {B : BesLev D ρ} {s : k} {n : Type} [Fintype n] [DecidableEq n]
    {FA : GlobalTheory.LocMod.Frame k B.A.rank n} {C : GlobalTheory.LocMod.Frame k B.V₀.rank (n ⊕ Unit)} (h : p.IsCoreFrame B s FA C) :
    B.o.qB.map (GlobalTheory.SliceModel.prH p) * C.β =
      fromCols 0 (Matrix.of fun i (_ : Unit) => s * GlobalTheory.SliceModel.prH p (B.ζ i)) := by sorry

alias «GlobalTheory».«CoreFrameLat».«qB_β» := P2M_GlobalTheory_CoreFrameLat_qB___e6bb05190a72
