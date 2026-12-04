-- Prove2me | Theorems.hex_60.hex_48.Thm_GlobalTheory_RawLift_Eu_placeSupportedDoubleCosetMap_bijective
-- name    : GlobalTheory.RawLift.Eu.placeSupportedDoubleCosetMap_bijective
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T10:44:24.259742+00:00
-- url     : https://prove2.me/theorems/6048dd9a-8b90-5e6f-a992-86e9630a40a6
-- title:
--   Eu: place Supported Double Coset Map bijective
-- statement:
--   The Eu construction uses the place Supported Double Coset Map bijective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RightTranslateOperatorMulLocalOperatorHasSum.lean#L174-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RightTranslateOperatorMulLocalOperatorHasSum.lean#L174-L203

import Mathlib
import Definitions.hex_ef.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LengthPosOfPosDef
import Definitions.hex_b1.hex_75.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdjFormula
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_ec.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TrivialLevelCosetRepresentativeMemLevel
import Definitions.hex_33.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RightTranslateOperatorMulLocalOperatorHasSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.RawLift
open Classical
noncomputable section
open GlobalTheory GlobalTheory.RawLift GlobalTheory.RawLift.Eu
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]

theorem GlobalTheory.RawLift.Eu.placeSupportedDoubleCosetMap_bijective {R : RealDat D A Ks} {i : Fin D.R.m} {v : HeightOneSpectrum (𝓞 D.host.F)}
    (C : Quotient (dcSetoid R i v) → Finset (GA D (Wc D i)))
    (hCs : ∀ b, ∀ δ ∈ C b, SuppF (Wc D i) (fid D v) δ)
    (hC : ∀ b, IsCosetRep (Wc D i) {k | k ∈ levW R i ∧ SuppF (Wc D i) (fid D v) k} (rep (Quotient.out b)) (C b)) :
    Function.Bijective (dcMap C hCs hC) := by sorry
