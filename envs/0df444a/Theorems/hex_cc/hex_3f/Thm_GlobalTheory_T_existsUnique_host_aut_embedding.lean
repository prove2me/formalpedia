-- Prove2me | Theorems.hex_cc.hex_3f.Thm_GlobalTheory_T_existsUnique_host_aut_embedding
-- name    : GlobalTheory.T.existsUnique_host_aut_embedding
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T10:12:39.130385+00:00
-- url     : https://prove2.me/theorems/cc3f08a8-240c-409f-a53e-c2aa7c89f0cc
-- title:
--   T: exists Unique host aut embedding
-- statement:
--   The T construction uses the exists Unique host aut embedding property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsUniqueHostAutEmbeddingStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsUniqueHostAutEmbeddingStatement.lean#L8-L9

import Mathlib
import Definitions.hex_e1.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueHostAutEmbedding
import Definitions.hex_37.hex_50.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_AdelicGroupAlgebraActionInjective
import Definitions.hex_4a.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushInvertible
import Definitions.hex_90.hex_58.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueHostAutEmbeddingStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.existsUnique_host_aut_embedding : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) [IsGalois ℚ E] (τ τ' : E →+* ℂ), τ (H.rt : E) = H.rt0 → τ' (H.rt : E) = H.rt0 → ∃! g : HostAut H, τ' = τ.comp g.σ.toRingHom := by sorry
