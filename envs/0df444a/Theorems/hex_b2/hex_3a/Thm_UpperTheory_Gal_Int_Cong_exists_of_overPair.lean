-- Prove2me | Theorems.hex_b2.hex_3a.Thm_UpperTheory_Gal_Int_Cong_exists_of_overPair
-- name    : UpperTheory.Gal.Int.Cong.exists_of_overPair
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:37:34.360481+00:00
-- url     : https://prove2.me/theorems/b23a7e56-fe20-56a3-acc5-0596e96ba677
-- title:
--   Cong: exists of over Pair
-- statement:
--   The Cong construction uses the exists of over Pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/IntegralStructures/CongruenceOddLevel/LacunaryBaseWeightAntitone.lean#L22-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/IntegralStructures/CongruenceOddLevel/LacunaryBaseWeightAntitone.lean#L22-L41

import Definitions.hex_e9.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_LimWPhi
import Definitions.hex_a6.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormLeOneOfIsIntegralInt
import Definitions.hex_8e.hex_38.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_CongruenceOddLevel_LacunaryBaseWeightAntitone
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.GalCut GlobalTheory.UnitaryBC GlobalTheory.Cong GlobalTheory.CongL GlobalTheory.CongW
open UpperTheory UpperTheory.Gal UpperTheory.Gal.Int UpperTheory.Gal.Int.Cong
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a : ℕ} {l : ℕ} [Fact l.Prime]

theorem UpperTheory.Gal.Int.Cong.exists_of_overPair (ι : Qbar l ≃+* ℂ) {v' : HeightOneSpectrum (𝓞 E)} {τ : E →+* ℂ} (h : OverPair ι v' τ) :
    ∃ u : HeightOneSpectrum (𝓞 E), OverPl ι τ u ∧ ¬ Apart u v' := by sorry
