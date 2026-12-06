-- Prove2me | Theorems.hex_a5.hex_ec.Thm_GlobalTheory_TwistDetStabAll_exists_finUnit_isDetRoot
-- name    : GlobalTheory.TwistDetStabAll.exists_finUnit_isDetRoot
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T04:36:11.756539+00:00
-- url     : https://prove2.me/theorems/a5ec9600-eb4a-5e40-948d-66ccf857e4b2
-- title:
--   Twist Det Stab All: exists fin Unit is Det Root
-- statement:
--   The Twist Det Stab All construction uses the exists fin Unit is Det Root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnitaryDetCharacterEqProdResidueGoodBaseFrame.lean#L22-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnitaryDetCharacterEqProdResidueGoodBaseFrame.lean#L22-L43

import Mathlib
import Definitions.hex_0a.hex_11.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdmissibleEmptyOfGood
import Definitions.hex_f0.hex_de.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_VacC
import Definitions.hex_7f.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DetCharacterProductFormula
import Definitions.hex_1b.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFinUnitIsDetRoot
import Definitions.hex_72.hex_30.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitaryDetCharacterEqProdResidueGoodBaseFrame
import Theorems.hex_71.hex_84.Thm_GlobalTheory_LatticeUnitRoot_exists_finUnit_isDetRoot

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum IsDedekindDomain NumberField Matrix GlobalTheory.ExportSeries GlobalTheory.ExportSeries.DualType
open Formalism.IndefR.Links (PolF)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.TwistDetStabAll
open Classical GlobalTheory.TwistDetStab
variable {D : D7}

theorem GlobalTheory.TwistDetStabAll.exists_finUnit_isDetRoot {V : HSp D} {β : GL (Fin V.rank) (Lev.EAf D)} {k : GA D V} (hk : k ∈ GfC V)
    (hst : Lev.finE V k ∈ St β) : ∃ x : (AE D)ˣ, Formalism.L2.Pj.FinUnit x ∧ IsDetRoot V k x := by sorry
