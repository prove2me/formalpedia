-- Prove2me | Theorems.hex_52.hex_69.Thm_GlobalTheory_Mem_Top_TwChar_exists_twDat_stagesOn
-- name    : GlobalTheory.Mem.Top.TwChar.exists_twDat_stagesOn
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:48:55.275172+00:00
-- url     : https://prove2.me/theorems/52698a8f-c366-5b9d-9da0-142f0ef533f4
-- title:
--   Tw Char: exists tw Dat stages On
-- statement:
--   The Tw Char construction uses the exists tw Dat stages On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NotMemSqOfRamificationIdx.lean#L414-L460
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NotMemSqOfRamificationIdx.lean#L414-L460

import Mathlib
import Definitions.hex_4f.hex_44.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AmbientBaseHeq
import Definitions.hex_86.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RationalRootsDef
import Definitions.hex_ff.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ToMapSurj
import Definitions.hex_e3.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TupTiedOfMuIs
import Definitions.hex_74.hex_38.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistedPlaceIndexMemFirstPairOfCompatibleChoice
import Definitions.hex_6e.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TupTiedOfMuIsW
import Definitions.hex_cd.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostCmEmbeddingProperties
import Definitions.hex_a7.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AbsNormPrimeIffInertiaDegEqOneAndFiniteRamified
import Definitions.hex_f2.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuationPowSubPowLt
import Definitions.hex_0e.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NotMemSqOfRamificationIdx
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_bb.hex_6d.Thm_GlobalTheory_Fc_Link_host
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top NumberField IsDedekindDomain
open Neutral.B1 Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.HeckeGal GlobalTheory.GalToHecke
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.TwChar
attribute [local instance 10000] torsionFree_field

theorem GlobalTheory.Mem.Top.TwChar.exists_twDat_stagesOn (X : Stages) (f : Fr X.B.toPre) (pl : Finset ℕ) (Wt : Set X.B.places.Pl)
    (hsub : ∀ w ∈ Wt, X.B.places.resChar w ∈ pl) (hc : ∀ w, X.B.places.conj w ∈ Wt ↔ w ∈ Wt)
    (s : X.B.places.Pl → X.toD7.ntw.Tw)
    (hl : ∀ w, X.toD7.ntw.l (s w) = X.B.places.resChar w)
    (hs : ∀ w ∈ Wt, s (X.B.places.conj w) = s w)
    (art : Ideles X.toD7.host.E →* Gab X.toD7.host.E X.toD7.nd.Om) (ha : IsGlobalArtin art)
    (A Q : X.toD7.ntw.Tw → Finset (PlE X.toD7.host)) (k : X.toD7.ntw.Tw → ℕ)
    (ψ : ∀ i, X.toD7.ntw.RCG i (Q i) →* (X.toD7.ntw.Ok i (k i))ˣ) (ι : ∀ i, RootIso X.toD7 i (k i)) (Av : ℕ → Finset ℕ)
    (hA : ∀ i (p : ℕ), p ∈ offSet X.B.toPre ∨ p ∈ Av (X.toD7.ntw.l i) → p.Prime → placesOver X.toD7.host.E p ⊆ ↑(A i))
    (hψ : ∀ w ∈ Wt, BlochKatoReduction.Gen.PsiOk (s w) (A (s w)) (Q (s w)) (k (s w)) (ψ (s w))) :
    (∀ i, BlochKatoReduction.Gen.PsiOk i (A i) (Q i) (k i) (ψ i) →
      ReadsPick art i (Q i) (k i) (ψ i) (ι i) (settingChar ha A Q k ψ ι i) ∧
      FrobPick i (Q i) (k i) (ψ i) (ι i) (settingChar ha A Q k ψ ι i) ∧
      IsPsi (H := X.toD7.host) (X.toD7.ntw.l i) (Q i) (settingChar ha A Q k ψ ι i) ∧
      (settingChar ha A Q k ψ ι i).OrderDvd (X.toD7.ntw.l i ^ k i) ∧
      Chr.IsTwist X.toD7.host (offSet X.B.toPre) (settingChar ha A Q k ψ ι i)) ∧
    ∃ T₁ : TwDat X.B, T₁.pl = pl ∧ T₁.Avoids Av ∧
      (∀ w ∈ Wt, T₁.psi w = settingChar ha A Q k ψ ι (s w) ∧ T₁.Q w = Q (s w) ∧ T₁.k w = k (s w)) ∧
      (∀ w, w ∉ Wt → T₁.psi w = 1 ∧ T₁.Q w = ∅ ∧ T₁.k w = 0) ∧
      ∀ S : Finset ℂ, (∀ z ∈ S, IsAlgebraic ℚ z) → ∃ (B' : Base) (h : Enl X.B B'), (∀ z ∈ S, ∃ x : B'.LL, B'.embLL x = z) ∧
        (∀ (w : B'.places.Pl) (z : ℂ), z ^ B'.places.resChar w ^ (pull h T₁).k w = 1 → ∃ x : B'.LL, B'.embLL x = z) ∧
        HEq ((pull h T₁).set (tr h.1 Fr f)) (T₁.set f) := by sorry
