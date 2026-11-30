-- Prove2me | Theorems.hex_68.hex_84.Thm_P2M_ModelDimension_genMap_germ__fd166984c612
-- name    : P2M_ModelDimension_genMap_germ__fd166984c612
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:29:28.876752+00:00
-- url     : https://prove2.me/theorems/68849d93-48c7-42de-b930-96f851e1fb08
-- title:
--   P2 M Model Dimension gen Map germ  fd166984c612: P2 M Model Dimension gen Map germ  fd166984c612
-- statement:
--   The P2 M Model Dimension gen Map germ  fd166984c612 construction uses the P2 M Model Dimension gen Map germ  fd166984c612 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/GenMapEqOfFactor.lean#L32-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/GenMapEqOfFactor.lean#L32-L38

import Mathlib
import Definitions.hex_9e.hex_36.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeEvalFractionField
import Definitions.hex_1f.hex_fc.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_GenMapEqOfFactor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open GlobalTheory.CompanionTheory.Ar
noncomputable section
open ModelDimension

theorem P2M_ModelDimension_genMap_germ__fd166984c612 {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X} (V : X.Opens)
    (hgV : genPt ξ ∈ V) (f : Γ(X, V)) (p : Cpt ξ) (hp : p.1 ∈ V) :
    genMap ξ p (X.presheaf.germ V p.1 hp f) =
      (X.presheaf.germ V (genPt ξ) hgV ≫ Scheme.stalkClosedPointTo ξ).hom f := by sorry

alias «ModelDimension».«genMap_germ'» := P2M_ModelDimension_genMap_germ__fd166984c612
