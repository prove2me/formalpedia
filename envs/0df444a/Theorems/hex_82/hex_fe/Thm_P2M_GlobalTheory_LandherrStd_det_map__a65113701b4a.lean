-- Prove2me | Theorems.hex_82.hex_fe.Thm_P2M_GlobalTheory_LandherrStd_det_map__a65113701b4a
-- name    : P2M_GlobalTheory_LandherrStd_det_map__a65113701b4a
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:28:49.723205+00:00
-- url     : https://prove2.me/theorems/82fec3c7-114e-5023-bcd4-47276a87e1b7
-- title:
--   P2 M Global Theory Landherr Std det map  a65113701b4a: P2 M Global Theory Landherr Std det map  a65113701b4a
-- statement:
--   The P2 M Global Theory Landherr Std det map  a65113701b4a construction uses the P2 M Global Theory Landherr Std det map  a65113701b4a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LandherrStandardDefiniteHermitianCmField.lean#L24-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LandherrStandardDefiniteHermitianCmField.lean#L24-L26

import Definitions.hex_b6.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CTUnitsLeft
import Definitions.hex_34.hex_35.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsOrthonormalOfUnimodular
import Definitions.hex_42.hex_22.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HeightOneSpectrumPlacesOverFiniteSet
import Definitions.hex_1d.hex_d4.Def_GroundTheory_GlobalFields_SemilocalAlgebras_Finite
import Definitions.hex_c3.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LandherrStandardDefiniteHermitianCmField
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT GlobalTheory.UnitaryClasses
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.LandherrStd
open GroundTheory.Global.SemiLocal
open scoped GroundTheory.Global.SemiLocal
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem P2M_GlobalTheory_LandherrStd_det_map__a65113701b4a {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) : (M.map f).det = f M.det := by sorry

alias «GlobalTheory».«LandherrStd».«det_map'» := P2M_GlobalTheory_LandherrStd_det_map__a65113701b4a
