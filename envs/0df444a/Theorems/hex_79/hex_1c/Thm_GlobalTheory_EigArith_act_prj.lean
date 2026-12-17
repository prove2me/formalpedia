-- Prove2me | Theorems.hex_79.hex_1c.Thm_GlobalTheory_EigArith_act_prj
-- name    : GlobalTheory.EigArith.act_prj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T09:01:21.920638+00:00
-- url     : https://prove2.me/theorems/791cf8e4-da41-5f3b-b425-e9402fe3656c
-- title:
--   Eig Arith: act prj
-- statement:
--   The Eig Arith construction uses the act prj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmTypeLatticeSymplecticBasis.lean#L35-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmTypeLatticeSymplecticBasis.lean#L35-L47

import Mathlib
import Definitions.hex_21.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNonarchimedeanW
import Definitions.hex_6c.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentTraceSeparatingElement
import Definitions.hex_37.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalizationAwayFromPrimeStatement
import Definitions.hex_d1.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentTriangularDecompositionStatement
import Definitions.hex_e9.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenvectorIntegralCompletionStatement
import Definitions.hex_0e.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentValuationBoundStatement
import Definitions.hex_be.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmTypeLatticeSymplecticBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam.Pad GlobalTheory.TrivFlag GlobalTheory.WholeFlag GlobalTheory.ConstLat
open scoped Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.EigArith
open Matrix
variable {E : Type} [Field E] [NumberField E] {F : Type} [Field F] [CharZero F] {N : ℕ}
  (A : 𝓞 E →+* Matrix (Fin N) (Fin N) F)
omit [CharZero F]

theorem GlobalTheory.EigArith.act_prj (τ : E →+* F) (a : 𝓞 E) : A a * prj A τ = τ (a : E) • prj A τ := by sorry
