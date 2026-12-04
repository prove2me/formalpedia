-- Prove2me | Theorems.hex_8e.hex_29.Thm_GlobalTheory_HeightCounting_nTied_locTied_of_built
-- name    : GlobalTheory.HeightCounting.nTied_locTied_of_built
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T02:37:27.997624+00:00
-- url     : https://prove2.me/theorems/8e29a7fd-9a5f-5c39-bc76-6ffbf4d34511
-- title:
--   Height Counting: n Tied loc Tied of built
-- statement:
--   The Height Counting construction uses the n Tied loc Tied of built property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NTiedLocTiedOfBuilt.lean#L16-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NTiedLocTiedOfBuilt.lean#L16-L19

import Mathlib
import Definitions.hex_dd.hex_c2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NonemptyAllIff
import Definitions.hex_45.hex_44.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormEqOneOfVEqZero
import Definitions.hex_b5.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NTiedLocTiedOfBuilt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting
  NumberField IsDedekindDomain Polynomial
open GlobalTheory GlobalTheory.HeightCounting

theorem GlobalTheory.HeightCounting.nTied_locTied_of_built : ∀ (hL : GlobalTheory.Published.LocalLanglandsGL), CgCmp hL → ∀ (D' : D7) (b : NBuilt hL D'),
    Nonempty (NormalizedHeckeDataPlaceholder D') ∧ Nonempty (Formalism.L2.LocTied D') := by sorry
