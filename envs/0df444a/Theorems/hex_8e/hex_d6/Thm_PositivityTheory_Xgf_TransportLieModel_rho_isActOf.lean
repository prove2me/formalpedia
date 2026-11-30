-- Prove2me | Theorems.hex_8e.hex_d6.Thm_PositivityTheory_Xgf_TransportLieModel_rho_isActOf
-- name    : PositivityTheory.Xgf.TransportLieModel.rho_isActOf
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:05:18.044437+00:00
-- url     : https://prove2.me/theorems/8ed6edf4-abf7-5cf0-9b67-1ba6e78d8c07
-- title:
--   Transport Lie Model: rho is Act Of
-- statement:
--   The Transport Lie Model construction uses the rho is Act Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/GModel.lean#L84-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/GModel.lean#L84-L85

import Definitions.hex_b9.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsTransition
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_fa.hex_23.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelFiniteProjectiveStatement
import Definitions.hex_7e.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModelBaseChange
import Definitions.hex_f3.hex_74.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_GModel
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
noncomputable section
open PositivityTheory PositivityTheory.Xgf PositivityTheory.Xgf.TransportLieModel
variable {S : Scheme.{0}} {G : Over S} [GrpObj G] {R : Type} [CommRing R] {x : Sp R ⟶ S}
variable {E : Type} [AddCommGroup E] [Module R E]

theorem PositivityTheory.Xgf.TransportLieModel.rho_isActOf {O : Type} [CommRing O] (act : OAct O G) (M : LieModel G x E) : M.IsActOf act.act (rho act M) := by sorry
