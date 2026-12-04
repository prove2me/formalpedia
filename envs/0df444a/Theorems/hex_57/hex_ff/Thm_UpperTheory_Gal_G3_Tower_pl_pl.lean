-- Prove2me | Theorems.hex_57.hex_ff.Thm_UpperTheory_Gal_G3_Tower_pl_pl
-- name    : UpperTheory.Gal.G3.Tower.pl_pl
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T22:29:38.08564+00:00
-- url     : https://prove2.me/theorems/57ff9bac-6c5c-594b-8c87-1d10507ecb52
-- title:
--   Tower: pl pl
-- statement:
--   The Tower construction uses the pl pl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/PAdicWittLattices/IsAdmissibleIntegralBasisChangeOne.lean#L38-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/PAdicWittLattices/IsAdmissibleIntegralBasisChangeOne.lean#L38-L41

import Definitions.hex_77.hex_02.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_BcMapFst
import Definitions.hex_36.hex_05.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TranscendenceTraces_IsWtZero
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_f5.hex_6c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_IsAdmissibleIntegralBasisChangeOne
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

theorem UpperTheory.Gal.G3.Tower.pl_pl {i j m : X.ι} {h h' : G} (a : X.admitted i j h) (a' : X.admitted j m h') (x : T.H (X.q m)) :
    X.pl T i j h (X.pl T j m h' x) = X.pl T i m (h' * h) x := by sorry
