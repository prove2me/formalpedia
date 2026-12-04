-- Prove2me | Theorems.hex_cc.hex_01.Thm_GlobalTheory_HolRead_AdExt_conj_mem_lie
-- name    : GlobalTheory.HolRead.AdExt.conj_mem_lie
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T00:12:21.951726+00:00
-- url     : https://prove2.me/theorems/cc0187a6-5c3a-5c98-9f81-ee8cc8839006
-- title:
--   Ad Ext: conj mem lie
-- statement:
--   The Ad Ext construction uses the conj mem lie property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicFormFrameExpansion.lean#L35-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicFormFrameExpansion.lean#L35-L43

import Mathlib
import Definitions.hex_36.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothReal
import Definitions.hex_70.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsExtensionTorusEquivariantOrthonormalFramesStatement
import Definitions.hex_f0.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableOnFramesOfKilledNilpotentDerivativStatement
import Definitions.hex_8f.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameUnitCorrespondenceStatement
import Definitions.hex_20.hex_32.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsSigmaList
import Definitions.hex_ff.hex_80.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryRealPointsStructureRealPlaces
import Definitions.hex_b6.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicFormFrameExpansion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Pj Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT GlobalTheory.HolRead
open GlobalTheory.SmoothForms GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies
open scoped TensorProduct InnerProductSpace Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HolRead GlobalTheory.HolRead.AdExt
variable {n : ℕ} {G S x : Matrix (Fin n) (Fin n) ℂ}

theorem GlobalTheory.HolRead.AdExt.conj_mem_lie (hx : IsUnit x.det) (h : xᴴ * G * x = S) {Z : Matrix (Fin n) (Fin n) ℂ}
    (hZ : Zᴴ * S + S * Z = 0) : (x * Z * x⁻¹)ᴴ * G + G * (x * Z * x⁻¹) = 0 := by sorry
