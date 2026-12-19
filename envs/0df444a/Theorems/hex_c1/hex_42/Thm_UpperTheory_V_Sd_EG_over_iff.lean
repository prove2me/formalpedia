-- Prove2me | Theorems.hex_c1.hex_42.Thm_UpperTheory_V_Sd_EG_over_iff
-- name    : UpperTheory.V.Sd.EG.over_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T18:53:08.021315+00:00
-- url     : https://prove2.me/theorems/c1427839-46be-597d-aa9c-5cda1044cf2e
-- title:
--   EG: over iff
-- statement:
--   The EG construction uses the over iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/IdeleGenerators/ClosedHeckeCosets/IsClosedSmall.lean#L131-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/IdeleGenerators/ClosedHeckeCosets/IsClosedSmall.lean#L131-L133

import Definitions.hex_6c.hex_db.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_ClosedHeckeCosets_HeckeIdealEnd
import Definitions.hex_94.hex_54.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_Adelise
import Definitions.hex_47.hex_e1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TemperedLocalComponents_RealExistenceFromPublished
import Definitions.hex_82.hex_09.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_ClsFacts
import Definitions.hex_95.hex_e3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PrimitiveFrobeniusFixed_PlaceBasic
import Definitions.hex_d2.hex_cb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PrimitiveFrobeniusFixed_PrimRam
import Definitions.hex_9c.hex_da.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChebotarevDegreeOne
import Definitions.hex_43.hex_2e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ChebotarevDegreeOneIffCheb_897d6ff5a2cb8115
import Definitions.hex_34.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HilbertClassFieldOfGlobalArtinReciprocity
import Definitions.hex_1f.hex_59.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_ClosedHeckeCosets_IsClosedSmall
import Theorems.hex_9c.hex_3b.Thm_GlobalTheory_ArcIdentity_over_iff
import Theorems.hex_45.hex_00.Thm_GlobalTheory_Cmp_SmallJumps_over_iff
import Theorems.hex_78.hex_b0.Thm_GlobalTheory_HeckeFrCompare_over_iff
import Theorems.hex_63.hex_7a.Thm_GlobalTheory_ObjExCompare_over_iff
import Theorems.hex_2d.hex_c9.Thm_GlobalTheory_ThetaPtMove_over_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Base UpperTheory.V.Published
open UpperTheory UpperTheory.V UpperTheory.V.Sd UpperTheory.V.Sd.EG
variable {l : ℕ} [hl : Fact l.Prime] {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]
omit [IsAlgClosure ℚ Ω]

theorem UpperTheory.V.Sd.EG.over_iff {A : ValuationSubring Ω} {w : Pl ℚ} (h : IsPlaceOver A w) (n : ℕ) : A.valuation (n : Ω) < 1 ↔ normV w ∣ n := by sorry
