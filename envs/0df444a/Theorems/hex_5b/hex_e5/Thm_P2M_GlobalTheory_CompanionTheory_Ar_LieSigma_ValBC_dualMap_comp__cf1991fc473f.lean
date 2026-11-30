-- Prove2me | Theorems.hex_5b.hex_e5.Thm_P2M_GlobalTheory_CompanionTheory_Ar_LieSigma_ValBC_dualMap_comp__cf1991fc473f
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_LieSigma_ValBC_dualMap_comp__cf1991fc473f
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:59:43.594134+00:00
-- url     : https://prove2.me/theorems/5be5aa16-7f3a-567d-bcc2-089f2166e0a3
-- title:
--   P2 M Global Theory Companion Theory Ar Lie Sigma Val BC dual Map comp  cf1991fc473f: P2 M Global Theory Companion Theory Ar Lie Sigma Val BC dual Map comp  cf1991fc473f
-- statement:
--   The P2 M Global Theory Companion Theory Ar Lie Sigma Val BC dual Map comp  cf1991fc473f construction uses the P2 M Global Theory Companion Theory Ar Lie Sigma Val BC dual Map comp  cf1991fc473f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LieValuePullbackFieldExt.lean#L15-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LieValuePullbackFieldExt.lean#L15-L17

import Mathlib
import Definitions.hex_de.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelComplexBaseChange
import Definitions.hex_96.hex_97.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValAtComplexEmbedding
import Definitions.hex_60.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieValuePullbackFieldExt
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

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

theorem P2M_GlobalTheory_CompanionTheory_Ar_LieSigma_ValBC_dualMap_comp__cf1991fc473f {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (g : B →+* C) (f : A →+* B) :
    dualMap (g.comp f) = (dualMap g).comp (dualMap f) := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«LieSigma».«ValBC».«dualMap_comp'» := P2M_GlobalTheory_CompanionTheory_Ar_LieSigma_ValBC_dualMap_comp__cf1991fc473f
