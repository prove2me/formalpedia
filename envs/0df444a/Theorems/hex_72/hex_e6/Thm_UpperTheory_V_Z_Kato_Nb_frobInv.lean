-- Prove2me | Theorems.hex_72.hex_e6.Thm_UpperTheory_V_Z_Kato_Nb_frobInv
-- name    : UpperTheory.V.Z.Kato.Nb.frobInv
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T18:31:53.550088+00:00
-- url     : https://prove2.me/theorems/72e66a5d-40d9-5895-82d3-71d20e080446
-- title:
--   Nb: frob Inv
-- statement:
--   The Nb construction uses the frob Inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/KatoQuadraticCharacters/EulerFactorBounds/FrobeniusConjugateInertia/FrobConjIne.lean#L106-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/KatoQuadraticCharacters/EulerFactorBounds/FrobeniusConjugateInertia/FrobConjIne.lean#L106-L116

import Definitions.hex_9c.hex_1e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_EulerFactorBounds_SPushPsi
import Definitions.hex_68.hex_cb.Def_ReciprocityTheory_GaloisValuations_ArithOfA
import Definitions.hex_43.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CyclotomicCharacterFrobV
import Definitions.hex_82.hex_09.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_ClsFacts
import Definitions.hex_57.hex_4b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_EulerFactorBounds_FrobeniusConjugateInertia_FrobConjIne
import Theorems.hex_5f.hex_33.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_det
import Theorems.hex_98.hex_c6.Thm_GlobalTheory_GLp_ParInd_InQ_det
import Theorems.hex_fd.hex_09.Thm_GlobalTheory_GalOfCusp_IsConjDual_trace
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ GlobalTheory.K4 GlobalTheory.KA UpperTheory.Kd.K4 UpperTheory.V.Z.Kato.Sym UpperTheory.V.Z.Kato.Nb
open scoped Matrix MatrixGroups Classical Pointwise
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Kato UpperTheory.V.Z.Kato.Nb
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω]

theorem UpperTheory.V.Z.Kato.Nb.frobInv {l : ℕ} [Fact l.Prime] {e : ℕ} {S : Finset Pl} {A : ValuationSubring Ω} {W : R2 Ω l} (h : Nf e S A W) {w : Pl}
    (hw : w ∉ S) {B B' : ValuationSubring Ω} {σ σ' : G ℚ Ω} (hB : IsPlaceOver B w) (hσ : IsFrob B (normV w) σ)
    (hB' : IsPlaceOver B' w) (hσ' : IsFrob B' (normV w) σ') :
    (mat W σ).trace = (mat W σ').trace ∧ (mat W σ).det = (mat W σ').det := by sorry
