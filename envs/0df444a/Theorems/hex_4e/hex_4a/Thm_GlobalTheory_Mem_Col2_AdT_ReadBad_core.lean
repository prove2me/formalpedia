-- Prove2me | Theorems.hex_4e.hex_4a.Thm_GlobalTheory_Mem_Col2_AdT_ReadBad_core
-- name    : GlobalTheory.Mem.Col2.AdT.ReadBad.core
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T05:04:43.695556+00:00
-- url     : https://prove2.me/theorems/4e4acc05-025f-5288-b7f2-a244b35f3d16
-- title:
--   Read Bad: core
-- statement:
--   The Read Bad construction uses the core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LevelElementAtBadPrimesIntegralAndNear.lean#L183-L219
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LevelElementAtBadPrimesIntegralAndNear.lean#L183-L219

import Mathlib
import Definitions.hex_5f.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftsInvOne
import Definitions.hex_39.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicMatrixCongruenceBadPrimeIffCompletion
import Definitions.hex_fc.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResidueEqZeroIff
import Definitions.hex_80.hex_73.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelFrameCharacterMulMovedPoint
import Definitions.hex_f2.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelElementAtBadPrimesIntegralAndNear
import Theorems.hex_d7.hex_18.Thm_Formalism_L2_Col_Fields_Ok_core
import Theorems.hex_5a.hex_39.Thm_Formalism_L2_Th1_F_EtaEis_core
import Theorems.hex_e4.hex_f4.Thm_Formalism_L2_Th1_F_ThreeTermRelation_core
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core
import Theorems.hex_91.hex_f9.Thm_GlobalTheory_Mem_ColAd_Sm_mulVec
import Theorems.hex_e8.hex_3a.Thm_GlobalTheory_UnRep_WeakApprox_core
import Theorems.hex_3f.hex_0c.Thm_PI_TwistedEisensteinNonvanishing_W_core

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.AdT Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.AdT GlobalTheory.Mem.Col2.AdT.ReadBad
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [StarRing E]
  {hc : Formalism.BasicNotions.CMData F E} {n : ℕ} {ST SG Q : Finset (HeightOneSpectrum (𝓞 E))}

theorem GlobalTheory.Mem.Col2.AdT.ReadBad.core {g m : GL (Fin n) (AfE F E)} {p : DecoF E n ST SG Q} {h : GLG E n SG} {c : GLQ E n Q}
    (h1 : IsPtOf hc g p) (h2 : IsPtOf hc (g * m) (((1, h, c) : UF E n × GLG E n SG × GLQ E n Q) • p))
    (P : HeightOneSpectrum (𝓞 E)) :
    (∀ r s, IntAtA (F := F) P ((m : Matrix (Fin n) (Fin n) (AfE F E)) r s)) ∧
    (∀ r s, IntAtA (F := F) P (((m⁻¹ : GL (Fin n) (AfE F E)) : Matrix (Fin n) (Fin n) (AfE F E)) r s)) ∧
    (∀ (hP : P ∈ SG) (G : Sp E n ≃ₗ[E] Sp E n), G ∈ Formalism.L2.Col.GLint E n P →
      (∀ x ∈ Formalism.L2.Col.stdAt E n P, Formalism.L2.Col.redV P (G x) = ((h ⟨P, hP⟩)⁻¹ : GL (Fin n) (𝓞 E ⧸ P.asIdeal)).1.mulVec (Formalism.L2.Col.redV P x)) →
      ∀ r s, Valued.v (adAt F P (((m⁻¹ * GlobalTheory.TwU.ratA F (toGLm E n G) : GL (Fin n) (AfE F E)) : Matrix (Fin n) (Fin n) (AfE F E)) r s) -
        (1 : Matrix (Fin n) (Fin n) (P.adicCompletion E)) r s) ≤ WithZero.exp (-1 : ℤ)) ∧
    (∀ (hP : P ∈ Q) (N : ℕ) r s, Valued.v (adAt F P (((m⁻¹ * GlobalTheory.TwU.ratA F (toGLm E n ((c ⟨P, hP⟩)⁻¹).1) : GL (Fin n) (AfE F E)) :
        Matrix (Fin n) (Fin n) (AfE F E)) r s) - (1 : Matrix (Fin n) (Fin n) (P.adicCompletion E)) r s) ≤ WithZero.exp (-(N : ℤ))) := by sorry
