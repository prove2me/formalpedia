-- Prove2me | Theorems.hex_ae.hex_ce.Thm_GlobalTheory_WeilUnramifiedCompare_liftOff_snd
-- name    : GlobalTheory.WeilUnramifiedCompare.liftOff_snd
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:31:26.917507+00:00
-- url     : https://prove2.me/theorems/aece17a6-ef90-4ac9-8079-22a265d9f3cf
-- title:
--   Weil Unramified Compare: lift Off snd
-- statement:
--   The Weil Unramified Compare construction uses the lift Off snd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/MemHermitianStandardLatticeIffPairingIntegral.lean#L100-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/MemHermitianStandardLatticeIffPairingIntegral.lean#L100-L125

import Mathlib
import Definitions.hex_8e.hex_bf.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedWeilUnr
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_04.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_ShiftMapsUpDown
import Definitions.hex_44.hex_3b.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_SymplHAddRight
import Definitions.hex_43.hex_28.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsResolution
import Definitions.hex_23.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MemHermitianStandardLatticeIffPairingIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta IsDedekindDomain NumberField
open scoped TensorProduct nonZeroDivisors
open GlobalTheory GlobalTheory.WeilUnramifiedCompare
open GlobalTheory.IndefiniteRowSideFullHecke.ShiftMapsUpDown (offS homInt homLat latFin latFinAA mapUp mapDown locPart gramFin AEf vacSign vacSignOf theta0
  HyperspecialFixesVacuum HomLatSelfDual mapUp_add mapUp_neg mapUp_zero)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F)))

theorem GlobalTheory.WeilUnramifiedCompare.liftOff_snd {E : Type} [AddCommGroup E] [Module F E] (z : AF F ⊗[F] E)
    (h1 : (fstA F).toLinearMap.rTensor E z = 0)
    (h2 : ∀ v ∈ S, (evalV F v).toLinearMap.rTensor E ((sndA F).toLinearMap.rTensor E z) = 0) :
    (liftOff F S).rTensor E ((sndA F).toLinearMap.rTensor E z) = z := by sorry
