-- Prove2me | Theorems.hex_d5.hex_48.Thm_GlobalTheory_Mem_Col2_TC_ReadsTop_mem_chi
-- name    : GlobalTheory.Mem.Col2.TC.ReadsTop.mem_chi
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T07:24:51.407536+00:00
-- url     : https://prove2.me/theorems/d548bed0-504c-552a-9365-b6cec854a6c9
-- title:
--   Reads Top: mem chi
-- statement:
--   The Reads Top construction uses the mem chi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/FixedVectorEqOfStandardData.lean#L31-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/FixedVectorEqOfStandardData.lean#L31-L52

import Mathlib
import Definitions.hex_8b.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StdLvPr
import Definitions.hex_2f.hex_5b.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwSymAll
import Definitions.hex_a8.hex_44.Def_Formalism_LocalToGlobal_HermitianForms_ExtraSym
import Definitions.hex_06.hex_6e.Def_Formalism_LocalToGlobal_KernelLattices_AdaptedEnt
import Definitions.hex_36.hex_62.Def_Formalism_LocalToGlobal_KernelLattices_KerMtPin
import Definitions.hex_24.hex_4c.Def_Formalism_LocalToGlobal_KernelLattices_KerMemPin
import Definitions.hex_93.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedVectorEqOfStandardData
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.Mem.Chr Formalism.UG Formalism.L2.Forms
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {B : Base} {X : PreX B.toPre} (I : TC B X) (l : I.Laws) (Z : Later B (I.cols l))
set_option maxHeartbeats 800000

theorem GlobalTheory.Mem.Col2.TC.ReadsTop.mem_chi {u : B.Word} {a : I.ι} {Ch : Type} {chOf : (I.stp u a B.R.m).Cl → Ch}
    {Lb : Ch → Submodule (𝓞 B.host.E) (Fin (B.R.N B.R.m) → B.host.E)} {U : Ch → Subgroup (GA B (B.R.N B.R.m))} {chi : ∀ β, U β →* ℂˣ}
    {y : (I.stp u a B.R.m).Cl → GA B (B.R.N B.R.m)} {st : ∀ c, (I.stp u a B.R.m).Stab c → GL (Fin (B.R.N B.R.m)) B.host.E}
    (h : I.ReadsTop l Z u a chOf Lb U chi y st) (c : (I.stp u a B.R.m).Cl) (d : XPt (B.primes X) B.R I.sel (I.tup a))
    (g' : GA B (B.R.N B.R.m - 1)) (g : GA B (B.R.N B.R.m)) (hc : ((I.stp u a B.R.m).rep c).1.1 = tilF I.sel (I.tup a) u d) (hd : PtOf g' d)
    (hg : IsExt (I.rec7 l Z) (z0 X u) (inclE (F := (I.rec7 l Z).host.F) (FiniteAdeleRing (𝓞 (I.rec7 l Z).host.F) (I.rec7 l Z).host.F)) g'.1 g.1) :
    ∃ hm : g⁻¹ * y c ∈ U (chOf c), chi (chOf c) ⟨_, hm⟩ = 1 := by sorry
