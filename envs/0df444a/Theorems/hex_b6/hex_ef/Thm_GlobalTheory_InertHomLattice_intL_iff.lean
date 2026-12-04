-- Prove2me | Theorems.hex_b6.hex_ef.Thm_GlobalTheory_InertHomLattice_intL_iff
-- name    : GlobalTheory.InertHomLattice.intL_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T17:06:00.551244+00:00
-- url     : https://prove2.me/theorems/b6efd873-45e1-5b25-9c0b-ef2ab3dfcbc8
-- title:
--   Inert Hom Lattice: int L iff
-- statement:
--   The Inert Hom Lattice construction uses the int L iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/InertPlaceHomLatticeComponentsScaledIntegral.lean#L19-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/InertPlaceHomLatticeComponentsScaledIntegral.lean#L19-L20

import Mathlib
import Definitions.hex_27.hex_35.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemIntMat
import Definitions.hex_ba.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemHomLatticeIffIntegralMatrixSplitChart
import Definitions.hex_91.hex_65.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InertPlaceHomLatticeComponentsScaledIntegral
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

theorem GlobalTheory.InertHomLattice.intL_iff {w : HeightOneSpectrum (𝓞 D.host.E)} (x : w.adicCompletion D.host.E) :
    x ∈ Formalism.UG.intL (w.adicCompletion D.host.E) ↔ x ∈ Formalism.UG.Ov D.host.E w := by sorry
