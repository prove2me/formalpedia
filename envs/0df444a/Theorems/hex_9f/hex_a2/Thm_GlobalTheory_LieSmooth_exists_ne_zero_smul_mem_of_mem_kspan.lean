-- Prove2me | Theorems.hex_9f.hex_a2.Thm_GlobalTheory_LieSmooth_exists_ne_zero_smul_mem_of_mem_kspan
-- name    : GlobalTheory.LieSmooth.exists_ne_zero_smul_mem_of_mem_kspan
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:48:28.215259+00:00
-- url     : https://prove2.me/theorems/9fa234c7-b0bd-551f-9544-233b61357913
-- title:
--   Lie Smooth: exists ne zero smul mem of mem kspan
-- statement:
--   The Lie Smooth construction uses the exists ne zero smul mem of mem kspan property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GradedIdealFgNeBot.lean#L12-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GradedIdealFgNeBot.lean#L12-L40

import Mathlib
import Definitions.hex_36.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LnStepFalse
import Definitions.hex_98.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedIdealFgNeBot
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections ReciprocityTheory.GeometryOfNumbersTheory Formalism.L2.Pj
open GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.Toroidal GlobalTheory.LocM.Frm GlobalTheory.HeightParts
open GlobalTheory.GradedNorm GlobalTheory.LieHt
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.LieSmooth
open GlobalTheory GlobalTheory.LieSmooth

theorem GlobalTheory.LieSmooth.exists_ne_zero_smul_mem_of_mem_kspan {K : Type} [Field K] [NumberField K] {V : Type} [AddCommGroup V]
    [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] (E : Submodule (𝓞 K) V) (x : V)
    (hx : x ∈ Submodule.span K (E : Set V)) : ∃ d : 𝓞 K, d ≠ 0 ∧ d • x ∈ E := by sorry
