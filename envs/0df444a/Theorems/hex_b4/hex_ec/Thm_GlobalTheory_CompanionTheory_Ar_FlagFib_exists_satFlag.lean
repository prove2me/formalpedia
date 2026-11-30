-- Prove2me | Theorems.hex_b4.hex_ec.Thm_GlobalTheory_CompanionTheory_Ar_FlagFib_exists_satFlag
-- name    : GlobalTheory.CompanionTheory.Ar.FlagFib.exists_satFlag
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:50:15.697466+00:00
-- url     : https://prove2.me/theorems/b4ec5f5c-a33b-4b04-b44a-ab7a778f21d0
-- title:
--   Flag Fib: exists sat Flag
-- statement:
--   The Flag Fib construction uses the exists sat Flag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/OrthogonalMetricFlagDegree.lean#L22-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/OrthogonalMetricFlagDegree.lean#L22-L30

import Mathlib
import Definitions.hex_65.hex_13.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsSubFibreSubFib
import Definitions.hex_ae.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsUnitNatCastStalk
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_37.hex_26.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsFlagBasisAtStalkStatement
import Definitions.hex_5b.hex_33.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelFrameSpansGenericStatement
import Definitions.hex_85.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModelBaseChangeStatement
import Definitions.hex_b2.hex_42.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelProjectiveGenericFibreStatement
import Definitions.hex_75.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_OrthogonalMetricHermitianBundleStatement
import Definitions.hex_b2.hex_41.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_OrthogonalMetricFlagDegree
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagFib
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar

theorem GlobalTheory.CompanionTheory.Ar.FlagFib.exists_satFlag {X : Scheme.{0}} {Ω : Type} [Field Ω] {G : Over X} [GrpObj G] {ξ : Sp Ω ⟶ X}
    {Li : Type} [AddCommGroup Li] [Module Ω Li] {L : Type} [Field L] [NumberField L] (M : LieModel G ξ Li)
    (z : Sp (𝓞 L) ⟶ X) (B : GroundTheory.Heights₂.Heights.HermitianBundle.{0} L) (MB : LieModel G z B.carrier) {r : ℕ}
    (b : Fin r → Li) (hr : ∀ i : ℕ, i ≤ r → Module.finrank (𝓞 L) (subFib M (flagStep Ω b i) z MB) = i) :
    ∃ A : SatFlag B r, ∀ i, A.F i = subFib M (flagStep Ω b i.val) z MB := by sorry
