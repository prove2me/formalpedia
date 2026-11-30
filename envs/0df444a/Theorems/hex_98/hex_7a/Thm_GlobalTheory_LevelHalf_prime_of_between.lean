-- Prove2me | Theorems.hex_98.hex_7a.Thm_GlobalTheory_LevelHalf_prime_of_between
-- name    : GlobalTheory.LevelHalf.prime_of_between
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:30:30.814027+00:00
-- url     : https://prove2.me/theorems/987a6387-d4e7-5c5b-9e68-c6f38ea7a9d5
-- title:
--   Level Half: prime of between
-- statement:
--   The Level Half construction uses the prime of between property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/PrimeOfBetween.lean#L21-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/PrimeOfBetween.lean#L21-L44

import Mathlib
import Definitions.hex_7e.hex_50.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_MarkSpec
import Definitions.hex_12.hex_99.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_Hat1
import Definitions.hex_eb.hex_29.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridge
import Definitions.hex_60.hex_4d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ComponentWModel
import Definitions.hex_2a.hex_85.Def_Formalism_LocalToGlobal_ProjectiveLattices_NormLaws
import Definitions.hex_aa.hex_64.Def_Formalism_LocalToGlobal_ProjectiveLattices_VolProofs
import Definitions.hex_5c.hex_72.Def_Formalism_LocalToGlobal_ProjectiveLattices_DatProofs
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_53.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Landherr__ExistsNormTensor_9eff20d6b37353d0
import Definitions.hex_d3.hex_51.Def_Formalism_LocalToGlobal_ProjectiveLattices_LevelPb
import Definitions.hex_90.hex_59.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PrimeOfBetween
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj
open AlgebraicGeometry CategoryTheory Limits ReciprocityTheory.ChartRestriction.G.Semi
open scoped TensorProduct Topology
open GlobalTheory.RecDict
open GlobalTheory GlobalTheory.LevelHalf

theorem GlobalTheory.LevelHalf.prime_of_between {K : Type} [Field K] [NumberField K] {p : ℕ} (hp : p.Prime)
    (hN : Ideal.absNorm (Ideal.span {(p : 𝓞 K)}) = p ^ 2) (J : Ideal (𝓞 K))
    (hle : Ideal.span {(p : 𝓞 K)} ≤ J) (h1 : J ≠ ⊤) (h2 : J ≠ Ideal.span {(p : 𝓞 K)}) :
    J.IsPrime ∧ J ≠ ⊥ := by sorry
