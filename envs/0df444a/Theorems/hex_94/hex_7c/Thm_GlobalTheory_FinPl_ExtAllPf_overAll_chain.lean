-- Prove2me | Theorems.hex_94.hex_7c.Thm_GlobalTheory_FinPl_ExtAllPf_overAll_chain
-- name    : GlobalTheory.FinPl.ExtAllPf.overAll_chain
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T06:47:01.333485+00:00
-- url     : https://prove2.me/theorems/947c86f3-605d-5134-951a-083f4cbbb9d3
-- title:
--   Ext All Pf: over All chain
-- statement:
--   The Ext All Pf construction uses the over All chain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExtensionByZeroAtSplitPlacesProof.lean#L116-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExtensionByZeroAtSplitPlacesProof.lean#L116-L128

import Mathlib
import Definitions.hex_55.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SmallPair
import Definitions.hex_2b.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DataAsCombinationsAtSplitPlacesProofStatement
import Definitions.hex_fa.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceChangeBaseVacuumHeisenbergCombinationStatement
import Definitions.hex_29.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceCombinationExtendByZeroOrthSumLineStatement
import Definitions.hex_86.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LatIndLastKerRow
import Definitions.hex_57.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsThetaFunOSourceSliceStatement
import Definitions.hex_6d.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsThetaFunOTargetSliceOrthogonalSumStatement
import Definitions.hex_76.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExtendByZeroLeftMemCoreLattice
import Definitions.hex_6b.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExtendByZeroRightMemCoreLattice
import Definitions.hex_fb.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LatticeOrthogonalSumLineAtSplitPlaceStatement
import Definitions.hex_9b.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExtensionByZeroAtSplitPlacesProof
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_a0.hex_81.Thm_Formalism_NormUnitaryCountingLemmas_NMul_comb
import Theorems.hex_f0.hex_e0.Thm_GlobalTheory_KerPow_HasGen_comb
import Theorems.hex_82.hex_66.Thm_GlobalTheory_KerPow_LocGen_comb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil GlobalTheory.SeeSaw ValuativeRel IsLocalRing GlobalTheory.FinPl
open GlobalTheory.IndefiniteRowSideFullHecke.AppendedVectorData (lastKer)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl.ExtZero
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.ExtAllPf
variable {D : D7}
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {ι : Type}
  {p : ι → SplitPt D k} {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}

theorem GlobalTheory.FinPl.ExtAllPf.overAll_chain (α : ∀ i, Frame (p i) S n') (β : ∀ i, Frame (p i) T n) (LS : Lat S) (LT : Lat T)
    (Φ : ι → Matrix n n' k → ℂ) (e : ι → WO S T →₀ ℂ)
    (hE : ∀ i f₀, Vac ψ S T LS LT (· = (p i).v) f₀ → Over ψ (α i) (β i) LS LT f₀ (Φ i) (comb ψ S T (e i) f₀))
    (hpres : ∀ i j, i ≠ j → ∀ g, Vac ψ S T LS LT (· = (p j).v) g → Vac ψ S T LS LT (· = (p j).v) (comb ψ S T (e i) g)) :
    ∀ (l : List ι), l.Nodup → ∀ f, (∀ i, Vac ψ S T LS LT (· = (p i).v) f) →
      OverAll ψ α β LS LT Φ l f (chainOp ψ S T e l f) := by sorry
