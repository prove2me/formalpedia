-- Prove2me | Theorems.hex_a3.hex_91.Thm_GlobalTheory_Proof_NarrowJetMoments_suppBar_eq
-- name    : GlobalTheory.Proof.NarrowJetMoments.suppBar_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:14:42.192594+00:00
-- url     : https://prove2.me/theorems/a391cc72-74ea-5c21-aec6-4a9d338452bd
-- title:
--   Narrow Jet Moments: supp Bar eq
-- statement:
--   The Narrow Jet Moments construction uses the supp Bar eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/NarrowJetMoments.lean#L32-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/NarrowJetMoments.lean#L32-L32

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
variable {E : Type} [Field E] [NumberField E] [StarRing E] {a b : ℕ}
variable {ST SG SG' : Finset (HeightOneSpectrum (𝓞 E))}

theorem GlobalTheory.Proof.NarrowJetMoments.suppBar_eq (d : Deco E a ST SG) (d' : Deco E b ST SG') : JetSumTable.suppBar d d' = StandardKernelAtTorus.suppPts d d' := by sorry
