-- Prove2me | Theorems.hex_bf.hex_65.Thm_PositivityTheory_Xgn_FramedPointSpecialization_exists_countable_field
-- name    : PositivityTheory.Xgn.FramedPointSpecialization.exists_countable_field
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:17:53.243194+00:00
-- url     : https://prove2.me/theorems/bf650782-d34a-525f-b1ef-690e00981cd4
-- title:
--   Framed Point Specialization: exists countable field
-- statement:
--   The Framed Point Specialization construction uses the exists countable field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/FramedPointSpecialization.lean#L44-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/FramedPointSpecialization.lean#L44-L77

import Mathlib
import Mathlib
import Definitions.hex_11.hex_21.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsConstMul
import Definitions.hex_36.hex_37.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenFrameFieldExtension
import Definitions.hex_29.hex_63.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenFrameIffEigenspaceBasis
import Definitions.hex_a0.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelFiniteBaseChange
import Definitions.hex_bb.hex_f0.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_FramedPointSpecialization
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.FramedPointSpecialization

theorem PositivityTheory.Xgn.FramedPointSpecialization.exists_countable_field {X : Scheme.{0}} {K F : Type} [CommRing K] [Countable K] [Field F] (s : X ⟶ Sp K)
    [LocallyOfFiniteType s] (y : Sp F ⟶ X) :
    ∃ (k : Type) (_ : Field k) (_ : Countable k) (f : k →+* F) (y₀ : Sp k ⟶ X), y = spMap f ≫ y₀ := by sorry
