-- Prove2me | Theorems.hex_a5.hex_85.Thm_GlobalTheory_ExpUniqCh0_SqZeroFactor_isLocalHom_of_field
-- name    : GlobalTheory.ExpUniqCh0.SqZeroFactor.isLocalHom_of_field
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T16:54:32.652484+00:00
-- url     : https://prove2.me/theorems/a585505d-8c6a-5e1c-90d3-c57af137326a
-- title:
--   Sq Zero Factor: is Local Hom of field
-- statement:
--   The Sq Zero Factor construction uses the is Local Hom of field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsSquareZeroLiftLocal.lean#L26-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsSquareZeroLiftLocal.lean#L26-L33

import Mathlib
import Definitions.hex_16.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MulCoeEqZero
import Definitions.hex_f2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedOfTangentMapInjective
import Definitions.hex_8e.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSquareZeroLiftLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory Formalism.L2.Pj GlobalTheory.Serre GlobalTheory.RayEv GlobalTheory.ExpUniqCh0
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ExpUniqCh0 GlobalTheory.ExpUniqCh0.SqZeroFactor

theorem GlobalTheory.ExpUniqCh0.SqZeroFactor.isLocalHom_of_field {S R : Type} [Field S] [CommRing R] [Nontrivial R] (f : S →+* R) : IsLocalHom f := by sorry
