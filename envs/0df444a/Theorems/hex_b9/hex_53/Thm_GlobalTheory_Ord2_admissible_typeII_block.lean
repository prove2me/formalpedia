-- Prove2me | Theorems.hex_b9.hex_53.Thm_GlobalTheory_Ord2_admissible_typeII_block
-- name    : GlobalTheory.Ord2.admissible_typeII_block
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T18:43:06.302463+00:00
-- url     : https://prove2.me/theorems/b95327d0-a44a-562b-bdf5-dd64158264cc
-- title:
--   Ord2: admissible type II block
-- statement:
--   The Ord2 construction uses the admissible type II block property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AdmissibleResidues/AdmissibleTypeIIBlock.lean#L35-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AdmissibleResidues/AdmissibleTypeIIBlock.lean#L35-L84

import Definitions.hex_b6.hex_a6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_AdmissibleTwistByDet
import Definitions.hex_14.hex_b7.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AdmissibleResidues_AdmissibleResidualOfHyp
import Definitions.hex_79.hex_23.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AdmissibleResidues_AdmissibleTypeIIBlock
import Theorems.hex_5f.hex_33.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_det
import Theorems.hex_98.hex_c6.Thm_GlobalTheory_GLp_ParInd_InQ_det
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.GalN.V
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
open GlobalTheory GlobalTheory.Ord2
open UpperTheory.V.Base UpperTheory.V.U3

theorem GlobalTheory.Ord2.admissible_typeII_block : U3.CohInp → ∀ {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {K : Type} [Field K] [NumberField K] [Algebra K Ω] {l : ℕ} [Fact l.Prime] {c : Coef l} {N : ℕ} [NeZero N] {e : ℕ} {ψ : DirichletCharacter c.O N} (D : U3.Dat Ω K c e ψ) {U : D.ULoc} {g₁ : G ℚ Ω}, D.Marked g₁ → ∀ {r : G ℚ Ω →* U3.GG 3 (PadicAlgCl l)} (_ : D.IsPt U g₁ r) (ι : Qbar l ≃+* ℂ), U3.TypeII D.η r → ∀ W : R2 Ω l, D.IsExt r W → Continuous W → (∀ g, (mat W g).det = ((D.η g : ℤˣ) : ℤ)) → D.IsModular ι W → admitted ι e W := by sorry
