-- Prove2me | Theorems.hex_6d.hex_bd.Thm_GlobalTheory_HtGen_FlagPoint_residueCharacteristic_eq
-- name    : GlobalTheory.HtGen.FlagPoint.residueCharacteristic_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T10:40:36.244485+00:00
-- url     : https://prove2.me/theorems/6dbde711-07c7-53ea-bc5c-aacb10029478
-- title:
--   Flag Point: residue Characteristic eq
-- statement:
--   The Flag Point construction uses the residue Characteristic eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagFramePrimeTangentCompat.lean#L20-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagFramePrimeTangentCompat.lean#L20-L24

import Mathlib
import Definitions.hex_d0.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitKOfIsAlgClosed
import Definitions.hex_cc.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentBasisTorsionCountStatement
import Definitions.hex_8d.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TangentSectionsOnNormalModel
import Definitions.hex_2e.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHomogeneousPolysTangentBasis
import Definitions.hex_bc.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAffineTangentBasisLocallyStatement
import Definitions.hex_f2.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IoOfLeOneIff
import Definitions.hex_50.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagFramePrimeTangentCompat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj
open GlobalTheory GlobalTheory.ArInt GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.Mean4O GlobalTheory.LineNorm GlobalTheory.CoverNorm GlobalTheory.VertForm GlobalTheory.HtGen
open Formalism.MainNotions.DIV.Cons (intO)
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
open GlobalTheory GlobalTheory.HtGen GlobalTheory.HtGen.FlagPoint
open GlobalTheory.LineNorm.Chart GlobalTheory.LieMet

theorem GlobalTheory.HtGen.FlagPoint.residueCharacteristic_eq {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) {q : ℕ} (hq : q.Prime)
    (hv : (q : 𝓞 F) ∈ v.asIdeal) : resP v = q := by sorry
