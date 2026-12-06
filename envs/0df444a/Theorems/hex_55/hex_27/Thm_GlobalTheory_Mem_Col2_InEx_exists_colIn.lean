-- Prove2me | Theorems.hex_55.hex_27.Thm_GlobalTheory_Mem_Col2_InEx_exists_colIn
-- name    : GlobalTheory.Mem.Col2.InEx.exists_colIn
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:56:19.207632+00:00
-- url     : https://prove2.me/theorems/55273634-0898-5fb5-9242-7d7466240698
-- title:
--   In Ex: exists col In
-- statement:
--   The In Ex construction uses the exists col In property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsColumnInputAssembled.lean#L195-L289
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsColumnInputAssembled.lean#L195-L289

import Mathlib
import Definitions.hex_d9.hex_7d.Def_Formalism_LocalToGlobal_Columns_RowFormsSel
import Definitions.hex_ae.hex_29.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsHalfPtIff
import Definitions.hex_92.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CmQuadraticFormEqAlternatingForm
import Definitions.hex_bf.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TrueColumnChoicesHeckeCharReferenceEqOne
import Definitions.hex_6d.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_HermitianCodeWordWeilElementMemQuadraticField
import Definitions.hex_f9.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NcardPrimesOverOfStabilizer
import Definitions.hex_a2.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsGaloisGe
import Definitions.hex_c2.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsTwistOfIsDelta
import Definitions.hex_e8.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CmInverseHalfDifferentMulRelativeDifferent
import Definitions.hex_41.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCommonField
import Definitions.hex_13.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFieldsPrimesOk
import Definitions.hex_09.hex_81.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NotMemVGsOfMemQE
import Definitions.hex_aa.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntMulMemInvHalfDifferent
import Definitions.hex_f4.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalAdditiveCharApply
import Definitions.hex_83.hex_53.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfCongSet
import Definitions.hex_a8.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResCharConj
import Definitions.hex_c2.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsColumnInputAssembled
import Theorems.hex_9c.hex_ba.Thm_Formalism_HC_Der_eta
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top NumberField IsDedekindDomain GlobalTheory.Mem.Col2
open Formalism.L2.Col (IsSel QE rowSG qOf XiUnitAt)
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.InEx

theorem GlobalTheory.Mem.Col2.InEx.exists_colIn (B : Base) (X : PreX B.toPre) (f : Top.Fr B.toPre) (hX : Oriented X f.P)
    (hsp : letI := B.host.cmStar; DiagSpaces B.sp) (hdu : ∀ u, (B.duStar u : ℝ) = duStarOf B.host (B.hcW u))
    (S : Set ℕ) (hT : ∀ u, B.T u ∈ S) (hg : ∀ i, B.host.g i ∈ S) (hram : ∀ p : ℕ, p.Prime → p ∣ B.host.condN → p ∈ S)
    (Ξ : Set (HChar B.host.E)) (hfin : Ξ.Finite) (h1 : 1 ∈ Ξ) (hd : f.del ∈ Ξ) (hd' : f.del' ∈ Ξ)
    (htw : ∀ ξ ∈ Ξ, Chr.IsTwist B.host S ξ) (hold : ∀ ξ ∈ Ξ, Holds B.embLL (2 * B.R.m) ξ)
    (hmu : ∀ j, (f.mu0 j).ValuesIn 0 B.embLL) (heta : f.eta.ValuesIn (1 / 2) B.embLL)
    (hsq : ∀ i, ∃ s : B.LL, s ^ 2 = (B.host.g i : B.LL))
    (sel : HeightOneSpectrum (𝓞 B.host.F) → HeightOneSpectrum (𝓞 B.host.E)) (hsel : IsSel B.fields sel)
    (J : AmbIn B.host) (hJ : J.Ok) :
    ∃ I : ColIn B X, I.Ok ∧ I.C = f ∧ I.S = S ∧ Set.range I.xi = Ξ ∧ I.sel = sel ∧ I.J = J ∧
      ∀ a, (I.cst a).M = B.R.m ∧ (I.cst a).A = B.R.m ∧ (I.cst a).B = B.R.m ∧
        ∀ P, P.1 ∉ (B.primes X).vGs → (I.cst a).D P = 2 * B.R.m := by sorry
