-- Prove2me | Theorems.hex_53.hex_66.Thm_GlobalTheory_LocCharSpan_kill
-- name    : GlobalTheory.LocCharSpan.kill
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T15:14:17.125411+00:00
-- url     : https://prove2.me/theorems/536610dc-e0b5-5212-9e56-e20e234bc99a
-- title:
--   Loc Char Span: kill
-- statement:
--   The Loc Char Span construction uses the kill property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsMulScalarClassEqSmulAddCoboundaryModPrimeP.lean#L37-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsMulScalarClassEqSmulAddCoboundaryModPrimeP.lean#L37-L44

import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_d9.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NsmulMemSpanOfCardLe
import Definitions.hex_4b.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LocalCharacterH1FiniteLevelsStatement
import Definitions.hex_04.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMulScalarClassEqSmulAddCoboundaryModPrimeP
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_75.hex_05.Thm_Formalism_DivisionValues_LocalCovolumeBasis_kill
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_AmpleLocal_kill
import Theorems.hex_df.hex_48.Thm_GlobalTheory_CatCoh_Desc_IsSec_kill
import Theorems.hex_53.hex_f8.Thm_PI_WeylForKWork_DimensionInduction_kill

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
open GlobalTheory GlobalTheory.LocCharSpan
open UpperTheory.V.X
variable {O Γ : Type} [CommRing O] [TopologicalSpace O] [Group Γ] [TopologicalSpace Γ]
omit [TopologicalSpace O]

theorem GlobalTheory.LocCharSpan.kill (p : O) (θ : Γ →* Oˣ) (h : H1 (Formalism.GaloisCohomology.scalRep (Lev p) θ)) : p • h = 0 := by sorry
