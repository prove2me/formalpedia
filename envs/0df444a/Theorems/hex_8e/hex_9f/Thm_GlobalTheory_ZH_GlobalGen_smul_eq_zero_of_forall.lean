-- Prove2me | Theorems.hex_8e.hex_9f.Thm_GlobalTheory_ZH_GlobalGen_smul_eq_zero_of_forall
-- name    : GlobalTheory.ZH.GlobalGen.smul_eq_zero_of_forall
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:25:42.375501+00:00
-- url     : https://prove2.me/theorems/8e9f8382-2281-5f97-b7f9-d2cc1c7932f4
-- title:
--   Global Gen: smul eq zero of forall
-- statement:
--   The Global Gen construction uses the smul eq zero of forall property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsGlobalGenerators.lean#L78-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsGlobalGenerators.lean#L78-L93

import Mathlib
import Definitions.hex_00.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArithBase
import Definitions.hex_37.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsMulPowMemOOfIsAffineOpen
import Definitions.hex_eb.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SpanEqSpanMinor
import Definitions.hex_d9.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGlobalGenerators
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open Matrix
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.GlobalGen
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] (S : ThetaSys o Ω)
variable {S}

theorem GlobalTheory.ZH.GlobalGen.smul_eq_zero_of_forall {T : AddSubgroup S.Gam} (hT : S.IsoFree T) (t : T)
    (h : ∀ c : T →+ ZMod S.N, c t = 0) : S.r • (t : S.Gam) = 0 := by sorry
