-- Prove2me | Theorems.hex_7b.hex_5e.Thm_GlobalTheory_Proof_NarrowJetMoments_closure_iff
-- name    : GlobalTheory.Proof.NarrowJetMoments.closure_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T10:03:00.479545+00:00
-- url     : https://prove2.me/theorems/7b5eb059-48f4-5157-b6ad-ab9864647642
-- title:
--   Narrow Jet Moments: closure iff
-- statement:
--   The Narrow Jet Moments construction uses the closure iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/NarrowJetMoments.lean#L46-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/NarrowJetMoments.lean#L46-L83

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_6a.hex_d7.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_ConjReal
import Definitions.hex_24.hex_26.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_JetSumTable
import Definitions.hex_cb.hex_e3.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_StandardKernelAtTorus
import Definitions.hex_46.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemDivsOfMem
import Definitions.hex_03.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NarrowJetMoments
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.NarrowJetMoments
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.Proof.NarrowJetMoments.closure_iff {H I : Type} (Z : Set H) (mom : H → I → ℂ_[p]) (G : Set I) (t : I → ℂ_[p]) (κ : ℂ_[p]) :
    JetSumTable.InIntClosure Z (fun x m => κ * mom x m) G t ↔ StandardKernelAtTorus.InMomClosure G t κ Z mom := by sorry
