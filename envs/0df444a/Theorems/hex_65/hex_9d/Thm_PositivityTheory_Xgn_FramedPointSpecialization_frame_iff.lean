-- Prove2me | Theorems.hex_65.hex_9d.Thm_PositivityTheory_Xgn_FramedPointSpecialization_frame_iff
-- name    : PositivityTheory.Xgn.FramedPointSpecialization.frame_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:17:56.280771+00:00
-- url     : https://prove2.me/theorems/659ddcce-dd4a-56c7-b2a5-0edf91536ab5
-- title:
--   Framed Point Specialization: frame iff
-- statement:
--   The Framed Point Specialization construction uses the frame iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/FramedPointSpecialization.lean#L79-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/FramedPointSpecialization.lean#L79-L99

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

theorem PositivityTheory.Xgn.FramedPointSpecialization.frame_iff {S : Scheme.{0}} {G : Over S} [GrpObj G] [IsCommMonObj G] {F : Type} [Field F] {x : Sp F ⟶ S}
    {V : Type} [AddCommGroup V] [Module F V] (M : LieModel G x V) {P : Type} [CommRing P] (act : OAct P G)
    (ρ : P →+* Module.End F V) (σ : P →+* F) (h : M.IsActOf act.act ρ) {n : ℕ} (u : Fin n → V) :
    IsEigFrame act x σ (fun i => M.pt (u i)) ↔
      LinearIndependent F u ∧ Submodule.span F (Set.range u) = eigSp ρ σ := by sorry
