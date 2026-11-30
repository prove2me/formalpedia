-- Prove2me | Theorems.hex_b1.hex_8d.Thm_GlobalTheory_WeilUnramifiedCompare_eq_sum_rankOne
-- name    : GlobalTheory.WeilUnramifiedCompare.eq_sum_rankOne
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:10:15.402773+00:00
-- url     : https://prove2.me/theorems/b18dc7d9-7cc6-5fce-870f-3a8f9b9c8afe
-- title:
--   Weil Unramified Compare: eq sum rank One
-- statement:
--   The Weil Unramified Compare construction uses the eq sum rank One property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/MemHermitianStandardLatticeIffPairingIntegral.lean#L213-L239
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/MemHermitianStandardLatticeIffPairingIntegral.lean#L213-L239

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

theorem GlobalTheory.WeilUnramifiedCompare.eq_sum_rankOne (A B : HSp D) (S : Finset (HeightOneSpectrum (𝓞 D.host.F))) {x : WA A B}
    (hx : x ∈ offS A B S) {n : ℕ} {p q : Fin n → Fin A.rank → D.host.E}
    (hpq : ∀ i i', ∑ k, star (q k i) * ∑ l, A.gram i' l * p k l = if i = i' then 1 else 0) :
    x = ∑ k, (Matrix.of fun i j => liftMul D.host.F S (star (q k i))
      ((mapUp A B x).mulVec (fun l => (1 : Af D.host.F) ⊗ₜ[D.host.F] p k l) j) : WA A B) := by sorry
