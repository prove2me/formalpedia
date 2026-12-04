-- Prove2me | Theorems.hex_6b.hex_14.Thm_GlobalTheory_InertHomLattice_compAt_sigR
-- name    : GlobalTheory.InertHomLattice.compAt_sigR
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T02:58:08.025211+00:00
-- url     : https://prove2.me/theorems/6b149ce6-2865-5d9e-97a0-ae7aa0b6558e
-- title:
--   Inert Hom Lattice: comp At sig R
-- statement:
--   The Inert Hom Lattice construction uses the comp At sig R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/InertPlaceHomLatticeComponentsScaledIntegral.lean#L22-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/InertPlaceHomLatticeComponentsScaledIntegral.lean#L22-L31

import Mathlib
import Definitions.hex_27.hex_35.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemIntMat
import Definitions.hex_ba.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemHomLatticeIffIntegralMatrixSplitChart
import Definitions.hex_91.hex_65.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InertPlaceHomLatticeComponentsScaledIntegral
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

theorem GlobalTheory.InertHomLattice.compAt_sigR {v : HeightOneSpectrum (𝓞 D.host.F)} {w : HeightOneSpectrum (𝓞 D.host.E)}
    (hv : w.under (𝓞 D.host.F) = v) {c : w.adicCompletion D.host.E →+* w.adicCompletion D.host.E}
    (hc : IsConjAt D.sp.cm.sig hv c) (y : Af D.host.F ⊗[D.host.F] D.host.E) :
    compAt D.host.F w (sigR (Af D.host.F) D.sp.cm.sig y) = c (compAt D.host.F w y) := by sorry
