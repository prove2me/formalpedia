-- Prove2me | Theorems.hex_57.hex_77.Thm_GlobalTheory_Mem_Col2_TC_ChiOffQ_clause2_alg
-- name    : GlobalTheory.Mem.Col2.TC.ChiOffQ.clause2_alg
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T10:40:18.451942+00:00
-- url     : https://prove2.me/theorems/57776e27-bc8c-5066-bdac-7b2c865e98f3
-- title:
--   Chi Off Q: clause2 alg
-- statement:
--   The Chi Off Q construction uses the clause2 alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsLevelJCharacterEqMemberOffPlaces.lean#L130-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsLevelJCharacterEqMemberOffPlaces.lean#L130-L133

import Mathlib
import Definitions.hex_a9.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartWiden
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_17.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLevelJCharacterEqMemberOffPlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.TC.ChiOffQ

theorem GlobalTheory.Mem.Col2.TC.ChiOffQ.clause2_alg {G B : Type} [Group G] [Group B] (ψ : G →* B) (ρ : G →* G) (χ1 : B →* ℂˣ) (chiJ : G →* ℂˣ)
    (κ : G) (κ' : B) (hρ : ρ κ = κ) (hψ : ψ κ = κ') : ((χ1.comp ψ) * chiJ * (chiJ.comp ρ)⁻¹) κ = χ1 κ' := by sorry
