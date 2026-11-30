-- Prove2me | Theorems.hex_d0.hex_83.Thm_GlobalTheory_Mass_RowPerp_perp_lattice
-- name    : GlobalTheory.Mass.RowPerp.perp_lattice
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:42:15.44161+00:00
-- url     : https://prove2.me/theorems/d0836135-0882-5149-bc52-b32b33c9e229
-- title:
--   Row Perp: perp lattice
-- statement:
--   The Row Perp construction uses the perp lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MemOfPerpPerp.lean#L103-L241
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MemOfPerpPerp.lean#L103-L241

import Mathlib
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_17.hex_37.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Stdform
import Definitions.hex_ae.hex_d2.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualLattice
import Definitions.hex_83.hex_16.Def_Formalism_HermitianLattices_HermitianLatticesProofs_GenusCovol
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_43.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemOfPerpPerp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.Mass Formalism.HermitianLatticesTheory Formalism.BasicNotions Formalism.MainNotions.S
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.Mass GlobalTheory.Mass.RowPerp
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
variable {W : Type} [AddCommGroup W] [Module K W] [FiniteDimensional K W] [Module (𝓞 K) W]
  [IsScalarTower (𝓞 K) K W]

theorem GlobalTheory.Mass.RowPerp.perp_lattice {h : V →ₗ⋆[K] V →ₗ[K] K} (hs : h.IsSymm) (hn : h.Nondegenerate)
    {h0 : W →ₗ⋆[K] W →ₗ[K] K} (hn0 : h0.Nondegenerate) (ι : W →ₗ[K] V) (hι : ∀ x y, h (ι x) (ι y) = h0 x y)
    (X : Submodule K V) (z : V) (T : 𝓞 K) (hT : T ≠ 0) (hz : h z z = -(T : K))
    (hXX : ∀ x ∈ X, ∀ y ∈ X, h x y = 0) (hXz : ∀ x ∈ X, h x z = 0) (hXι : ∀ x ∈ X, ∀ w, h x (ι w) = 0)
    (hzι : ∀ w, h z (ι w) = 0) (hsp : ∀ v, (∀ x ∈ X, h x v = 0) → h z v = 0 → ∃ w, v - ι w ∈ X)
    {Λ : Submodule (𝓞 K) V} (hΛ : Submodule.IsLattice K Λ) (hu : IsUnimodular h Λ) (hzΛ : z ∈ Λ)
    (hprim : ∀ c : K, (∃ l ∈ Λ, c • z - l ∈ X) → ∃ o : 𝓞 K, (o : K) = c)
    (L : Submodule (𝓞 K) W) (hL : ∀ w, w ∈ L ↔ ∃ l ∈ Λ, ι w - l ∈ X) :
    IsIntLat h0 L ∧ Nonempty ((↥(dual h0 L) ⧸ L.comap (dual h0 L).subtype) ≃ₗ[𝓞 K] (𝓞 K ⧸ Ideal.span {T})) := by sorry
