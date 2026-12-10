-- Prove2me | Theorems.hex_8c.hex_91.Thm_GlobalTheory_LocM_Check_htBlowup_level
-- name    : GlobalTheory.LocM.Check.htBlowup_level
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T05:45:15.133427+00:00
-- url     : https://prove2.me/theorems/8c918d6c-79ce-5a5b-b03a-4debf245ae58
-- title:
--   Check: ht Blowup level
-- statement:
--   The Check construction uses the ht Blowup level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/HomShInvOfGIso.lean#L151-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/HomShInvOfGIso.lean#L151-L160

import Mathlib
import Definitions.hex_e8.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MultiplicationLatticeSecond
import Definitions.hex_c6.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsProperToroidalModelStructureMap
import Definitions.hex_ed.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_HomShInvOfGIso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts Formalism.MainNotions.BoundaryLocalData GlobalTheory.ShFam
open Formalism.MainNotions.DIV.Cons (SCF intO)
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.Check
variable {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A} {p : ℕ}

theorem GlobalTheory.LocM.Check.htBlowup_level (ct : At S κ p) {sh : ShfSt ct} {hq : HTpSt ct} (hm : HTmSt ct sh hq) {n m : ℕ} (hn : 3 ≤ n)
    (hm' : 3 ≤ m) {Z : ct.Mdl} (h₁ : hm.IsHTBlowup Z (ct.Xn n)) (h₂ : hm.IsHTBlowup Z (ct.Xn m)) : n = m := by sorry
