-- Prove2me | Theorems.hex_c9.hex_55.Thm_GlobalTheory_RealSymplForm_tr_J_left
-- name    : GlobalTheory.RealSymplForm.tr_J_left
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:57:37.613404+00:00
-- url     : https://prove2.me/theorems/c9556537-6066-5a06-8f02-f455405cb958
-- title:
--   Real Sympl Form: tr J left
-- statement:
--   The Real Sympl Form construction uses the tr J left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/RealSymplecticFormAlternatingInvariantDefinite.lean#L76-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/RealSymplecticFormAlternatingInvariantDefinite.lean#L76-L81

import Mathlib
import Definitions.hex_ab.hex_13.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasSign
import Definitions.hex_08.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_OmAtSmulRight
import Definitions.hex_93.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealSymplecticFormAlternatingInvariantDefinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FockCompare GlobalTheory.VacUnique
open GlobalTheory GlobalTheory.RealSymplForm
open scoped ComplexOrder MatrixOrder
variable {k m n : ℕ}

theorem GlobalTheory.RealSymplForm.tr_J_left {G s : Matrix (Fin n) (Fin n) ℂ} {H t : Matrix (Fin m) (Fin m) ℂ} (hG : IsCartanInv G s)
    (x y : Matrix (Fin m) (Fin n) ℂ) :
    (G⁻¹ * yᴴ * H * cplxO s t x).trace = Complex.I * ((G * s)⁻¹ * yᴴ * (H * t) * x).trace := by sorry
