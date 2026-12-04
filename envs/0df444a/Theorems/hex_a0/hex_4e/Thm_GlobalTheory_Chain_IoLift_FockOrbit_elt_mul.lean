-- Prove2me | Theorems.hex_a0.hex_4e.Thm_GlobalTheory_Chain_IoLift_FockOrbit_elt_mul
-- name    : GlobalTheory.Chain.IoLift.FockOrbit.elt_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T10:31:32.426528+00:00
-- url     : https://prove2.me/theorems/a04ed03d-deb7-51e3-91ff-29e1532023c1
-- title:
--   Fock Orbit: elt mul
-- statement:
--   The Fock Orbit construction uses the elt mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SignBlockDeterminantNeZeroOfMemMaxCompact.lean#L121-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SignBlockDeterminantNeZeroOfMemMaxCompact.lean#L121-L126

import Mathlib
import Definitions.hex_75.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteSupport
import Definitions.hex_12.hex_80.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SubstitutionTotalDegreeLe
import Definitions.hex_ee.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOnAtTau
import Definitions.hex_45.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SignBlockDeterminantNeZeroOfMemMaxCompact
import Theorems.hex_1f.hex_7d.Thm_GlobalTheory_IndefiniteRowSideFullHecke_KTypeExtension_rep_mem_kFin
import Theorems.hex_8c.hex_a0.Thm_GlobalTheory_TwoStepUnipotent_elt_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open Matrix MeasureTheory GlobalTheory.Chain GlobalTheory.Chain.RealIt
open GlobalTheory.IndefiniteRowSideFullHecke.KTypeExtension (kFin KVec KMap maxCpt rep_mem_kFin)
open scoped TensorProduct InnerProductSpace Classical
open GlobalTheory.Chain.IoLift
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Chain GlobalTheory.Chain.IoLift GlobalTheory.Chain.IoLift.FockOrbit
open GlobalTheory.IndefiniteRowSideFullHecke.RaisingLoweringOperators GlobalTheory.PointAtPlaceHom
variable {D : D7}

theorem GlobalTheory.Chain.IoLift.FockOrbit.elt_mul {θ : InfFam D} (hθ : IsInfFam θ) {W : HSp D} {S' : D.what₂.Tau → SPar} (M' : DSModel W S')
    (τ : D.what₂.Tau) {a b : Matrix (Fin W.rank) (Fin W.rank) ℂ} (ha : a ∈ Formalism.REAL.Kset (M'.ε τ))
    (hb : b ∈ Formalism.REAL.Kset (M'.ε τ)) : elt θ M' τ (a * b) = elt θ M' τ a * elt θ M' τ b := by sorry
