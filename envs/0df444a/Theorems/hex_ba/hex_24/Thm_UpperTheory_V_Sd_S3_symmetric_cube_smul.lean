-- Prove2me | Theorems.hex_ba.hex_24.Thm_UpperTheory_V_Sd_S3_symmetric_cube_smul
-- name    : UpperTheory.V.Sd.S3.symmetric_cube_smul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T13:54:56.437728+00:00
-- url     : https://prove2.me/theorems/ba240a90-70d5-5507-bd00-ce045e169016
-- title:
--   S3: symmetric cube smul
-- statement:
--   The S3 construction uses the symmetric cube smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/IdeleGenerators/AdjointLowWeight/SymmetricCubeSymplecticSimilitude.lean#L62-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/IdeleGenerators/AdjointLowWeight/SymmetricCubeSymplecticSimilitude.lean#L62-L65

import Definitions.hex_f3.hex_d2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_WeightChange
import Definitions.hex_6b.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_NearSplit
import Definitions.hex_c8.hex_7e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_AdjointLowWeight_SymmetricCubeSymplecticSimilitude
import Theorems.hex_a8.hex_ad.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_M2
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
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing Polynomial UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement
open GlobalTheory.CuspRep GlobalTheory.GalOfCusp UpperTheory.V.Af UpperTheory.V.Ws
open UpperTheory UpperTheory.V UpperTheory.V.Sd UpperTheory.V.Sd.S3
variable {R R' : Type} [CommRing R] [CommRing R']
variable {u : R} (hu : 3 * u = 1)
include hu

theorem UpperTheory.V.Sd.S3.symmetric_cube_smul (a : R) (g : M2 R) : s3 u (a • g) = a ^ 3 • s3 u g := by sorry
