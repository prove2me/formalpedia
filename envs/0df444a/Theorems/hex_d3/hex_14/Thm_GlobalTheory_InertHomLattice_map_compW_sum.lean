-- Prove2me | Theorems.hex_d3.hex_14.Thm_GlobalTheory_InertHomLattice_map_compW_sum
-- name    : GlobalTheory.InertHomLattice.map_compW_sum
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T17:06:30.874155+00:00
-- url     : https://prove2.me/theorems/d3140841-9dc6-527c-91ab-70eb174ddb71
-- title:
--   Inert Hom Lattice: map comp W sum
-- statement:
--   The Inert Hom Lattice construction uses the map comp W sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/InertPlaceHomLatticeComponentsScaledIntegral.lean#L99-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/InertPlaceHomLatticeComponentsScaledIntegral.lean#L99-L119

import Mathlib
import Definitions.hex_27.hex_35.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemIntMat
import Definitions.hex_ba.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemHomLatticeIffIntegralMatrixSplitChart
import Definitions.hex_91.hex_65.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InertPlaceHomLatticeComponentsScaledIntegral
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum GlobalTheory.LFun GlobalTheory.AdelicU GlobalTheory.PRep GlobalTheory.FinZeta GlobalTheory.AdelicScalar GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues GlobalTheory.LiftRows
open Formalism.IndefR.Lev (levG levChi IsBaseFrame)
open Formalism.UG (IsUnifV qV IsUnramInv GU KU IsInertAt Hecke dosetInd IsCommensurated)
open Formalism.MainNotions.SchurIrreducible (IsSplit)
open GlobalTheory.LGrp (IsUnitarisable IsIrrSmooth bcParam)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.InertHomLattice
variable {D : D7}

theorem GlobalTheory.InertHomLattice.map_compW_sum (S T : HSp D) {v : HeightOneSpectrum (𝓞 D.host.F)} {w : HeightOneSpectrum (𝓞 D.host.E)}
    (hv : w.under (𝓞 D.host.F) = v) {c : w.adicCompletion D.host.E →+* w.adicCompletion D.host.E}
    (hc : IsConjAt D.sp.cm.sig hv c) (a₀ : D.host.E)
    (Y : Matrix (Fin T.rank) (Fin S.rank) (w.adicCompletion D.host.E))
    (A : Matrix (Fin T.rank) (Fin T.rank) (w.adicCompletion D.host.E))
    (A' : Matrix (Fin S.rank) (Fin S.rank) (w.adicCompletion D.host.E)) :
    Matrix.map (∑ i, ∑ j, GlobalTheory.LatticeStable.liftFin D (singleAt D.host.F w (Y i j)) •
      GlobalTheory.SplitHomLattice.rk S T a₀ (fun k => singleAt D.host.F w (A' k j)) (fun k => singleAt D.host.F w (A k i)) : WO S T)
      (GlobalTheory.InertHomIdx.compW D w) =
    algebraMap D.host.E (w.adicCompletion D.host.E) a₀ •
      (A * Y * (Formalism.UG.cT c A' * S.gram.map (algebraMap D.host.E (w.adicCompletion D.host.E)))) := by sorry
