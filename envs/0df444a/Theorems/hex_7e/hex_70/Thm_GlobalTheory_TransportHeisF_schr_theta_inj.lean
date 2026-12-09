-- Prove2me | Theorems.hex_7e.hex_70.Thm_GlobalTheory_TransportHeisF_schr_theta_inj
-- name    : GlobalTheory.TransportHeisF.schr_theta_inj
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-09T17:58:33.554661+00:00
-- url     : https://prove2.me/theorems/7e70b342-9bcd-5aae-8dd1-cb3d0fb399f9
-- title:
--   Transport Heis F: schr theta inj
-- statement:
--   The Transport Heis F construction uses the schr theta inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TransportedWeilDatumCMPreservesSchwartzHeisenber.lean#L105-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TransportedWeilDatumCMPreservesSchwartzHeisenber.lean#L105-L156

import Mathlib
import Definitions.hex_24.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransportF
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_d3.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzDeterminedBySchrodingerThetaValues
import Definitions.hex_43.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryPairOfTransposedGramInverseGram
import Definitions.hex_a7.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTransformRationalDarbouxQuasiInvariantCmStatement
import Definitions.hex_85.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTransformHasLevelCmExtensionStatement
import Definitions.hex_87.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousThetaTransformRationalDarbouxCmStatement
import Definitions.hex_25.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffThetaTransformRealLinesCmExtensionStatement
import Definitions.hex_75.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransportedWeilDatumCMPreservesSchwartzHeisenber
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
noncomputable section
open GlobalTheory GlobalTheory.TransportHeisF
open Formalism.IndefR.DatumF
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
open scoped Classical

theorem GlobalTheory.TransportHeisF.schr_theta_inj (ψ : AddChar (AF F) ℂ) (hψ : IsCharAF F ψ) (κ : Type) [Fintype κ] :
    ∀ φ ∈ schA F κ, ∀ φ' ∈ schA F κ,
      (∀ w : (κ → AF F) × (κ → AF F), thetaSum F (schr ψ w φ) = thetaSum F (schr ψ w φ')) → φ = φ' := by sorry
