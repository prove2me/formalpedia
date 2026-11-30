-- Prove2me | Theorems.hex_bb.hex_82.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_PtHt_Arch_CocharsBC_isTanAt_comp
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.PtHt.Arch.CocharsBC.isTanAt_comp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:17:21.979497+00:00
-- url     : https://prove2.me/theorems/bb820a02-88e4-5cab-ad1a-093af37bc032
-- title:
--   Cochars BC: is Tan At comp
-- statement:
--   The Cochars BC construction uses the is Tan At comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/TorusOverLieModelBaseChange.lean#L18-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/TorusOverLieModelBaseChange.lean#L18-L21

import Mathlib
import Definitions.hex_42.hex_26.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorusOver
import Definitions.hex_fa.hex_fc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCocharLieLieModel
import Definitions.hex_22.hex_84.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorusOverLieModelBaseChange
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.PtHt GlobalTheory.CompanionTheory.Ar.Cusp.PtHt.Arch GlobalTheory.CompanionTheory.Ar.Cusp.PtHt.Arch.CocharsBC
open GlobalTheory.CompanionTheory.Ar.TorusModel

theorem GlobalTheory.CompanionTheory.Ar.Cusp.PtHt.Arch.CocharsBC.isTanAt_comp {S : Scheme.{0}} {R : Type} [CommRing R] {H G : Over S} [GrpObj H] [GrpObj G] (i : H ⟶ G)
    [IsMonHom i] (x : Sp R ⟶ S) (v : epsAt x ⟶ H) (hv : IsTanAt H x v) : IsTanAt G x (v ≫ i) := by sorry
