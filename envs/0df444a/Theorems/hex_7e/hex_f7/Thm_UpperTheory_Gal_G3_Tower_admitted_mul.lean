-- Prove2me | Theorems.hex_7e.hex_f7.Thm_UpperTheory_Gal_G3_Tower_admitted_mul
-- name    : UpperTheory.Gal.G3.Tower.admitted.mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T22:34:02.086218+00:00
-- url     : https://prove2.me/theorems/7ef7b766-4441-5803-911f-2992fa938755
-- title:
--   admitted: mul
-- statement:
--   The admitted construction uses the mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/PAdicWittLattices/IsAdmissibleIntegralBasisChangeOne.lean#L28-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/PAdicWittLattices/IsAdmissibleIntegralBasisChangeOne.lean#L28-L29

import Definitions.hex_77.hex_02.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_BcMapFst
import Definitions.hex_36.hex_05.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TranscendenceTraces_IsWtZero
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_f5.hex_6c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_IsAdmissibleIntegralBasisChangeOne
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC GlobalTheory.GalV GlobalTheory.HodgeCoh TensorProduct
universe u v
open UpperTheory UpperTheory.Gal UpperTheory.Gal.G3
open UpperTheory.Gal.G3.Tower
variable {B : Scheme.{0}} {G : Type} [Group G] (X : Tower B G) {R : Type} [Field R] (T : Th.{u} B R)

theorem UpperTheory.Gal.G3.Tower.admitted.mul {X : Tower B G} {i j m : X.ι} {h h' : G} (a : X.admitted i j h) (a' : X.admitted j m h') : X.admitted i m (h' * h) := by sorry
