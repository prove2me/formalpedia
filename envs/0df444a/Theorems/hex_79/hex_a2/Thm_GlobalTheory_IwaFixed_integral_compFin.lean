-- Prove2me | Theorems.hex_79.hex_a2.Thm_GlobalTheory_IwaFixed_integral_compFin
-- name    : GlobalTheory.IwaFixed.integral_compFin
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T14:19:51.786812+00:00
-- url     : https://prove2.me/theorems/79a29160-05ce-5aa3-8a96-1a2548c6139a
-- title:
--   Iwa Fixed: integral comp Fin
-- statement:
--   The Iwa Fixed construction uses the integral comp Fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ConjFixedIntegralIsUnitOrIdemSubUnit.lean#L33-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ConjFixedIntegralIsUnitOrIdemSubUnit.lean#L33-L56

import Mathlib
import Definitions.hex_1e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WittCoreEmbeddingPreservesSupportedUnitarySubgro
import Definitions.hex_d7.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicPointComponentsAtPlacesLatticesVacua
import Definitions.hex_f7.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CharConjFixedEqOne
import Definitions.hex_16.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ConjFixedIntegralIsUnitOrIdemSubUnit
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer GlobalTheory.MixModel GlobalTheory.IwaPlace Matrix
noncomputable section
open IsDedekindDomain NumberField
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
open GlobalTheory GlobalTheory.IwaFixed
open GlobalTheory.FinPlLoc
variable {D : D7}

theorem GlobalTheory.IwaFixed.integral_compFin (v : Pl D) {z : Af D.host.F ⊗[D.host.F] D.host.E} (hz : z ∈ intAE D) :
    (intIn D v).IsIntegralElem (GlobalTheory.IndefiniteRowSideFullHecke.UnramifiedCharacter.compFin D v z) := by sorry
