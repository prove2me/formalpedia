-- Prove2me | Theorems.hex_c5.hex_bb.Thm_SheetDecomposition_hasSig_iff
-- name    : SheetDecomposition.hasSig_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T15:14:54.935672+00:00
-- url     : https://prove2.me/theorems/c5bbf302-b7e3-45c6-b28d-4911c0d6943d
-- title:
--   Sheet Decomposition: has Sig iff
-- statement:
--   The Sheet Decomposition construction uses the has Sig iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/BaseUnifSig.lean#L70-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/BaseUnifSig.lean#L70-L80

import Definitions.hex_d4.hex_3d.Def_Development_WeilBound_CoreStatements_VolumeEquality_BaseUnifDefs
import Definitions.hex_75.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CuspCorrespondenceBound
import Definitions.hex_65.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsEmbLabel
import Definitions.hex_54.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LabelEmbCompInjective
import Definitions.hex_ad.hex_01.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_Rt0NeZero
import Definitions.hex_12.hex_69.Def_Development_WeilBound_CoreStatements_VolumeEquality_BaseUnifSig
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open SheetDecomposition
open AlgebraicGeometry CategoryTheory Limits NumberField MeasureTheory Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Tor.Level H} {Xo : Moduli D l}
  {c : Coeff l}

theorem SheetDecomposition.hasSig_iff (κ : c.F →+* ℂ) (ρ : c.F) (hρ : (ρ : ℂ) = H.rt0) (hκ : κ ρ = H.rt0) (p q : ℕ)
    (sm : CMType H → CMType H ⊕ CMType H) (j j' : ℕ)
    (hs : sm = Sum.inr ∧ j = p ∧ j' = q ∨ sm = Sum.inl ∧ j = q ∧ j' = p) {g : ℕ} {Λ : Type}
    [AddCommGroup Λ] [Module (𝓞 E) Λ] (R : RiemLat E g Λ) :
    R.HasSig (fun τ => κ.comp (labelEmb c (sm τ))) j j' ↔ HasRk H p q R := by sorry
