-- Prove2me | Theorems.hex_92.hex_d9.Thm_GlobalTheory_LocM_Check_nrm_secOf_mul
-- name    : GlobalTheory.LocM.Check.nrm_secOf_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T05:38:52.796777+00:00
-- url     : https://prove2.me/theorems/92d9d9fb-8e42-5fe0-bad3-33948a15e5c5
-- title:
--   Check: nrm sec Of mul
-- statement:
--   The Check construction uses the nrm sec Of mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/HomShInvOfGIso.lean#L129-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/HomShInvOfGIso.lean#L129-L132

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

theorem GlobalTheory.LocM.Check.nrm_secOf_mul (ct : At S κ p) (sh : ShfSt ct) {F : ct.Sh ct.Xm} (φ : ct.GIso sh.oX F) (y : ct.Pt ct.Xm) :
    ct.nrm F (sh.secOf φ) y * ct.nrm (sh.homSh F sh.oX) (sh.isoSec (sh.isoSymm φ)) y = 1 := by sorry
