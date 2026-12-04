-- Prove2me | Theorems.hex_9c.hex_9d.Thm_UpperTheory_Gal_G3_Tower_pl_eq
-- name    : UpperTheory.Gal.G3.Tower.pl_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T22:56:06.801622+00:00
-- url     : https://prove2.me/theorems/9c9d0121-d5af-5a6c-a513-49600066c623
-- title:
--   Tower: pl eq
-- statement:
--   The Tower construction uses the pl eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/PAdicWittLattices/IsAdmissibleIntegralBasisChangeOne.lean#L36-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/PAdicWittLattices/IsAdmissibleIntegralBasisChangeOne.lean#L36-L36

import Definitions.hex_77.hex_02.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_BcMapFst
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

theorem UpperTheory.Gal.G3.Tower.pl_eq {i j : X.ι} {h : G} (a : X.admitted i j h) : X.pl T i j h = T.pull (X.tr i j h a.1 a.2) (X.tr_q ..) := by sorry
