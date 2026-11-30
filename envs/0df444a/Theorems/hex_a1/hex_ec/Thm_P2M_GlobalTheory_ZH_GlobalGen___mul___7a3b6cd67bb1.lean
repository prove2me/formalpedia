-- Prove2me | Theorems.hex_a1.hex_ec.Thm_P2M_GlobalTheory_ZH_GlobalGen___mul___7a3b6cd67bb1
-- name    : P2M_GlobalTheory_ZH_GlobalGen___mul___7a3b6cd67bb1
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T11:58:09.843835+00:00
-- url     : https://prove2.me/theorems/a1eccf3f-420c-537f-8ce9-2f8082d3188c
-- title:
--   P2 M Global Theory ZH Global Gen   mul   7a3b6cd67bb1: P2 M Global Theory ZH Global Gen   mul   7a3b6cd67bb1
-- statement:
--   The P2 M Global Theory ZH Global Gen   mul   7a3b6cd67bb1 construction uses the P2 M Global Theory ZH Global Gen   mul   7a3b6cd67bb1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsGlobalGenerators.lean#L60-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsGlobalGenerators.lean#L60-L62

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

theorem P2M_GlobalTheory_ZH_GlobalGen___mul___7a3b6cd67bb1 {T : AddSubgroup S.Gam} (hT : S.IsoFree T) (s t : T) :
    S.ρ s * S.ρ t = S.ρ (s + t : T) := by sorry

alias «GlobalTheory».«ZH».«GlobalGen».«ρ_mul_ρ» := P2M_GlobalTheory_ZH_GlobalGen___mul___7a3b6cd67bb1
