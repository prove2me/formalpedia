-- Prove2me | Theorems.hex_55.hex_f6.Thm_GlobalTheory_CompanionTheory_Ar_LieSigma_ValBC_stalk_key
-- name    : GlobalTheory.CompanionTheory.Ar.LieSigma.ValBC.stalk_key
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:59:43.34879+00:00
-- url     : https://prove2.me/theorems/55f6e3d8-cf29-559a-a0a9-5fbd23928433
-- title:
--   Val BC: stalk key
-- statement:
--   The Val BC construction uses the stalk key property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LieValuePullbackFieldExt.lean#L19-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LieValuePullbackFieldExt.lean#L19-L40

import Mathlib
import Definitions.hex_de.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelComplexBaseChange
import Definitions.hex_96.hex_97.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValAtComplexEmbedding
import Definitions.hex_60.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieValuePullbackFieldExt
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LieSigma GlobalTheory.CompanionTheory.Ar.LieSigma.ValBC
open GlobalTheory.CompanionTheory.Ar.RootHt.PullVal
variable {X : Scheme.{0}} {Ω : Type} [Field Ω]

theorem GlobalTheory.CompanionTheory.Ar.LieSigma.ValBC.stalk_key {K K' : Type} [Field K] [Field K'] (w : Spec (CommRingCat.of K) ⟶ X)
    (w' : Spec (CommRingCat.of K') ⟶ X) (f : K →+* K') (e : Spec.map (CommRingCat.ofHom f) ≫ w = w') :
    ∃ hc : centre w' = centre w, X.presheaf.stalkSpecializes (specializes_of_eq hc) ≫
      Scheme.stalkClosedPointTo w' = Scheme.stalkClosedPointTo w ≫ CommRingCat.ofHom f := by sorry
