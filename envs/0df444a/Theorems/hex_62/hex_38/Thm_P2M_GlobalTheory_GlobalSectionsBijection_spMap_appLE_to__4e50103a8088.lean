-- Prove2me | Theorems.hex_62.hex_38.Thm_P2M_GlobalTheory_GlobalSectionsBijection_spMap_appLE_to__4e50103a8088
-- name    : P2M_GlobalTheory_GlobalSectionsBijection_spMap_appLE_to__4e50103a8088
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T00:08:46.461969+00:00
-- url     : https://prove2.me/theorems/62380545-9d84-5631-9408-0ee3b2d02dbc
-- title:
--   P2 M Global Theory Global Sections Bijection sp Map app LE to  4e50103a8088: P2 M Global Theory Global Sections Bijection sp Map app LE to  4e50103a8088
-- statement:
--   The P2 M Global Theory Global Sections Bijection sp Map app LE to  4e50103a8088 construction uses the P2 M Global Theory Global Sections Bijection sp Map app LE to  4e50103a8088 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RatioLocalFunctionsGeometricFibreDescendsBase.lean#L17-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RatioLocalFunctionsGeometricFibreDescendsBase.lean#L17-L20

import Mathlib
import Definitions.hex_83.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsCan
import Definitions.hex_6b.hex_85.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFunctionOfSmoothLocalDescentReducedStatement
import Definitions.hex_92.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RatioLocalFunctionsGeometricFibreDescendsBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.ThetaTrace GlobalTheory.HkFam GlobalTheory.Frames GlobalTheory.HeckeEx
open GlobalTheory.IndefiniteRowSideFullHecke.FibrePushforwardExistenceTori (IsLinHom IsLieImg IsThGen IsHeckeIsog)
open GlobalTheory GlobalTheory.GlobalSectionsBijection

theorem P2M_GlobalTheory_GlobalSectionsBijection_spMap_appLE_to__4e50103a8088 {T Ω : Type} [CommRing T] [CommRing Ω] (χ : T →+* Ω) (a : T) :
    ((spMap χ).appLE ⊤ ⊤ le_top).hom (toΓ T a) = toΓ Ω (χ a) := by sorry

alias «GlobalTheory».«GlobalSectionsBijection».«spMap_appLE_toΓ» := P2M_GlobalTheory_GlobalSectionsBijection_spMap_appLE_to__4e50103a8088
